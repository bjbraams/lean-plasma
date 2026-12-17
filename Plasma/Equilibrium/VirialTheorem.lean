/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.FluidDynamics.Magnetohydrodynamics.StaticEquilibrium
public import Plasma.FluidDynamics.Magnetohydrodynamics.Basic
public import Plasma.SpaceAndTime.Space.Integrals.Box
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-!

# The virial theorem

A plasma cannot confine itself without external currents or walls.

## i. Overview

In a static equilibrium the total stress `T = (p + B² / (2 μ₀)) I - B B / μ₀` has no divergence. The
divergence of the vector `x ⬝ T` is therefore the trace of `T`, which is `3 p + B² / (2 μ₀)`. The
integral of this positive quantity over a box is the flux of `x ⬝ T` through the faces of the box.

If the fields decrease so fast at large distances that the flux tends to zero, then the pressure and
the magnetic field vanish everywhere. A plasma cannot be confined by the magnetic field of its own
currents alone. The theorem assumes that the equations of equilibrium hold in all of space. It does
not apply in a region that contains external conductors, where mechanical forces balance the
magnetic force.

## ii. Key results

- `Plasma.virialFlux` : The vector `x ⬝ T`.
- `FluidDynamics.IsStaticEquilibrium.div_virialFlux` : Its divergence.
- `FluidDynamics.IsStaticEquilibrium.integral_box_virial` : The virial theorem for a box.
- `FluidDynamics.IsStaticEquilibrium.eq_zero_of_tendsto_boxFlux` : A self-confined equilibrium is
  trivial.

## iii. Table of contents

- A. The virial identity
- B. The absence of self-confined equilibria

## iv. References

* V. D. Shafranov, Plasma equilibrium in a magnetic field. [ref: shafranov_1966]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open FluidDynamics

open Electromagnetism.ThreeDimension

open Electromagnetism Filter InnerProductSpace Matrix MeasureTheory Space Topology

variable {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}

/-!

## A. The virial identity

-/

/-- The contraction `x ⬝ T` of the position with the total stress. -/
noncomputable def virialFlux (𝓕 : FreeSpace) (p : Space → ℝ) (B : Space → EuclideanSpace ℝ (Fin 3))
    (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => ∑ i, x i * mhdStress 𝓕 (p x) (B x) i j

/-- The components of the total stress are continuously differentiable if the pressure and the
magnetic field are. -/
private lemma contDiff_mhdStress (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 1 B) (i j : Fin 3) :
    ContDiff ℝ 1 fun x => mhdStress 𝓕 (p x) (B x) i j := by
  have hBi (i : Fin 3) : ContDiff ℝ 1 fun x => B x i := by fun_prop
  simp only [mhdStress, tensionTensor, Matrix.of_apply, inner_eq_three]
  split_ifs <;> fun_prop

/-- The components of the vector `x ⬝ T` are continuously differentiable if the pressure and the
magnetic field are. -/
private lemma contDiff_virialFlux (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 1 B) (j : Fin 3) :
    ContDiff ℝ 1 fun x => virialFlux 𝓕 p B x j := by
  have hT := contDiff_mhdStress (𝓕 := 𝓕) hp hB
  simp only [virialFlux, Fin.sum_univ_three]
  fun_prop

/-- In a static equilibrium the divergence of `x ⬝ T` is `3 p + B² / (2 μ₀)`. -/
lemma _root_.FluidDynamics.IsStaticEquilibrium.div_virialFlux
    (h : IsStaticEquilibrium 𝓕 B J p) (hp : ContDiff ℝ 1 p)
    (hB : ContDiff ℝ 1 B) (x : Space) :
    (∇ ⬝ virialFlux 𝓕 p B) x = 3 * p x + ⟪B x, B x⟫_ℝ / (2 * 𝓕.μ₀) := by
  have hT (i j : Fin 3) : DifferentiableAt ℝ (fun x => mhdStress 𝓕 (p x) (B x) i j) x :=
    ((contDiff_mhdStress hp hB i j).differentiable one_ne_zero) x
  have hx (i : Fin 3) : DifferentiableAt ℝ (fun x : Space => x i) x := by fun_prop
  have h1 (j : Fin 3) : ∂[j] (fun x => virialFlux 𝓕 p B x j) x =
      ∑ i, (x i * ∂[j] (fun x => mhdStress 𝓕 (p x) (B x) i j) x +
        mhdStress 𝓕 (p x) (B x) i j * if j = i then 1 else 0) := by
    simp only [virialFlux, Space.deriv_eq]
    rw [fderiv_fun_sum fun i _ => (hx i).fun_mul (hT i j), _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul (hx i) (hT i j)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← Space.deriv_eq,
      Space.deriv_component]
  have h2 (i : Fin 3) : ∑ j, ∂[j] (fun x => mhdStress 𝓕 (p x) (B x) i j) x = 0 := by
    rw [sum_deriv_mhdStress (hp.differentiable one_ne_zero) (hB.differentiable one_ne_zero)
      (h.div_eq_zero x) (h.ampere x), h.force_balance x trivial]
    exact sub_self _
  rw [← trace_mhdStress]
  simp only [Space.div, h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h2, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply]

/-- The virial theorem for a box. -/
theorem _root_.FluidDynamics.IsStaticEquilibrium.integral_box_virial
    (h : IsStaticEquilibrium 𝓕 B J p) (hp : ContDiff ℝ 1 p)
    (hB : ContDiff ℝ 1 B) {a b : Fin 3 → ℝ} (hab : a ≤ b) :
    ∫ y in Set.Icc a b, (3 * p (pointOfCoord y) +
      ⟪B (pointOfCoord y), B (pointOfCoord y)⟫_ℝ / (2 * 𝓕.μ₀)) =
        boxFlux (virialFlux 𝓕 p B) a b := by
  rw [← integral_box_div_eq_boxFlux (contDiff_virialFlux hp hB) hab]
  simp only [h.div_virialFlux hp hB]

/-!

## B. The absence of self-confined equilibria

-/

/-- A continuous nonnegative function on three-dimensional space is zero if its integrals over the
cubes about the origin vanish. -/
private lemma eq_zero_of_integral_box_eq_zero {g : (Fin 3 → ℝ) → ℝ} (hcont : Continuous g)
    (hg0 : ∀ y, 0 ≤ g y)
    (hzero : ∀ R, 0 ≤ R → ∫ y in Set.Icc (fun _ => -R) (fun _ => R), g y = 0) (y : Fin 3 → ℝ) :
    g y = 0 := by
  set R := ‖y‖ + 1
  have hR : 0 ≤ R := by positivity
  have hsub : Metric.ball (0 : Fin 3 → ℝ) R ⊆ Set.Icc (fun _ => -R) fun _ => R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 (i : Fin 3) := abs_le.mp ((norm_le_pi_norm z i).trans hz.le)
    exact ⟨fun i => (h1 i).1, fun i => (h1 i).2⟩
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg0)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)).mp (hzero R hR)
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub h1
  exact Measure.eqOn_open_of_ae_eq (g := 0) h2 Metric.isOpen_ball hcont.continuousOn
    continuousOn_const (by simp [R] : y ∈ Metric.ball 0 R)

/-- An equilibrium in all of space with nonnegative pressure is trivial if the flux of `x ⬝ T`
through the surface of large cubes tends to zero. -/
lemma _root_.FluidDynamics.IsStaticEquilibrium.eq_zero_of_tendsto_boxFlux
    (h : IsStaticEquilibrium 𝓕 B J p) (hp : ContDiff ℝ 1 p)
    (hB : ContDiff ℝ 1 B) (hp0 : ∀ x, 0 ≤ p x)
    (hlim : Tendsto (fun R : ℝ => boxFlux (virialFlux 𝓕 p B) (fun _ => -R) fun _ => R) atTop
      (𝓝 0)) (x : Space) : p x = 0 ∧ B x = 0 := by
  have hμ := 𝓕.μ₀_pos
  set g : (Fin 3 → ℝ) → ℝ := fun y => 3 * p (pointOfCoord y) +
    ⟪B (pointOfCoord y), B (pointOfCoord y)⟫_ℝ / (2 * 𝓕.μ₀) with hg
  have hg0 (y : Fin 3 → ℝ) : 0 ≤ g y := by
    have h1 := hp0 (pointOfCoord y)
    have h2 : 0 ≤ ⟪B (pointOfCoord y), B (pointOfCoord y)⟫_ℝ := real_inner_self_nonneg
    simp only [hg]
    positivity
  have hcont : Continuous g := by
    have h1 := (contDiff_pointOfCoord (k := 0)).continuous
    have h2 := hp.continuous.comp h1
    have h3 := hB.continuous.comp h1
    exact (h2.const_mul 3).add ((h3.inner h3).div_const _)
  -- The integral over each cube vanishes because it increases with the cube.
  have hint (R : ℝ) : IntegrableOn g (Set.Icc (fun _ => -R) fun _ => R) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hzero (R : ℝ) (hR : 0 ≤ R) : ∫ y in Set.Icc (fun _ => -R) (fun _ => R), g y = 0 := by
    refine le_antisymm (ge_of_tendsto hlim ?_) (setIntegral_nonneg measurableSet_Icc
      fun y _ => hg0 y)
    filter_upwards [eventually_ge_atTop R] with R' hR'
    rw [← h.integral_box_virial hp hB (fun _ => by simp only; linarith)]
    refine setIntegral_mono_set (hint R') (Eventually.of_forall hg0) ?_
    have hsub : Set.Icc (fun _ : Fin 3 => -R) (fun _ => R) ⊆ Set.Icc (fun _ => -R') fun _ => R' :=
      Set.Icc_subset_Icc (fun _ => neg_le_neg hR') fun _ => hR'
    exact Eventually.of_forall hsub
  have hgx := eq_zero_of_integral_box_eq_zero hcont hg0 hzero fun i => x i
  have hx : pointOfCoord (fun i => x i) = x := by
    ext i
    simp
  simp only [hg, hx] at hgx
  have h1 := hp0 x
  have h2 : 0 ≤ ⟪B x, B x⟫_ℝ := real_inner_self_nonneg
  have h3 : 0 ≤ ⟪B x, B x⟫_ℝ / (2 * 𝓕.μ₀) := by positivity
  have h4 : p x = 0 := by linarith
  refine ⟨h4, ?_⟩
  have h5 : ⟪B x, B x⟫_ℝ / (2 * 𝓕.μ₀) = 0 := by linarith
  rw [div_eq_zero_iff, or_iff_left (by positivity)] at h5
  exact inner_self_eq_zero.mp h5

end Plasma
