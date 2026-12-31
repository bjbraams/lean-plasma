/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.DisplacementEnergy
public import Alpha.SpaceAndTime.TimeAndSpace.BoxEvolution
public import Mathlib.Analysis.SpecialFunctions.Exp
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!

# The energy principle for a plasma in a box

Solutions that start from a displacement with negative potential energy grow exponentially.

## i. Overview

A static equilibrium of ideal magnetohydrodynamics fills a box with rigid walls. Its magnetic field
is tangent to the walls. A small displacement `ξ(t, x)` that is tangent to the walls satisfies
`ρ ∂²ξ/∂t² = F ξ` with the force operator `F`. The potential energy of a displacement is
`δW = -1/2 ∫ ξ ⬝ F ξ` and the inertia is `N = ∫ ρ |ξ|²`.

The force operator is symmetric. It follows that the sum of the kinetic energy `1/2 ∫ ρ |∂ξ/∂t|²`
and the potential energy `δW` is constant, and that the inertia has the second derivative
`2 ∫ ρ |∂ξ/∂t|² - 4 δW`. There are two consequences for a displacement `ξ₀` with `δW(ξ₀) < 0`:

* a solution that starts from `ξ₀` at rest has an inertia of at least `N(ξ₀) - 2 δW(ξ₀) t²`;
* a solution that starts from `ξ₀` with the velocity `λ ξ₀`, where `λ² N(ξ₀) = -2 δW(ξ₀)`, has an
  inertia of at least `N(ξ₀) exp (2 λ t)`.

These are statements on given solutions, which are classical solutions with continuous third
derivatives. The existence of a solution for given initial values is not proved. A solution that is
tangent to the walls at all times can start from `ξ₀` only if the force `F ξ₀` is also tangent to
the walls, and this is not the case for most displacements. The equation of motion is assumed in the
box. The equilibrium is taken as the restriction to the box of an equilibrium in all of space.

## ii. Key results

- `FluidDynamics.IsLinearizedMotion` : Solutions of the linearized equation of motion.
- `FluidDynamics.IsLinearizedMotion.energy_eq` : The conservation of energy.
- `FluidDynamics.IsLinearizedMotion.quadratic_growth` : Growth of a solution that starts at rest.
- `FluidDynamics.IsLinearizedMotion.exponential_growth` : Exponential growth.
- `FluidDynamics.exists_rate_of_displacementPotential_neg` : The growth rate of a displacement with
  negative energy.
- `FluidDynamics.exponential_growth_of_displacementPotential_neg` : The growth of solutions that
  start from a displacement with negative energy.

## iii. Table of contents

- A. Inertia and potential energy
- B. The equation of motion
- C. The virial and the energy
- D. Growth of unstable displacements

## iv. References

* I. B. Bernstein, E. A. Frieman, M. D. Kruskal and R. M. Kulsrud, An energy principle for
  hydromagnetic stability problems. [ref: bernstein_etal_1958]
* G. Laval, C. Mercier and R. Pellat, Necessity of the energy principles for magnetostatic
  stability. [ref: laval_mercier_pellat_1965]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace FluidDynamics

open TimeAndSpace

open Electromagnetism InnerProductSpace Matrix MeasureTheory Space Time

/-!

## A. Inertia and potential energy

-/

/-- The inertia form `∫ ρ ξ ⬝ η` of two vector fields in the box with the corners `a` and `b`. -/
noncomputable def boxInertia (ρ : Space → ℝ) (a b : Fin 3 → ℝ)
    (ξ η : Space → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y in Set.Icc a b, ρ (pointOfCoord y) * ⟪ξ (pointOfCoord y), η (pointOfCoord y)⟫_ℝ

/-- The potential energy `-1/2 ∫ ξ ⬝ F ξ` of the displacement `ξ` of the plasma in a box, with the
force operator `F` of ideal magnetohydrodynamics. -/
noncomputable def displacementPotential (𝓕 : FreeSpace) (γ : ℝ)
    (B J : Space → EuclideanSpace ℝ (Fin 3)) (p : Space → ℝ) (a b : Fin 3 → ℝ)
    (ξ : Space → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2) * ∫ y in Set.Icc a b,
    ⟪ξ (pointOfCoord y), forceOperator 𝓕 γ B J p ξ (pointOfCoord y)⟫_ℝ

variable {ρ : Space → ℝ} {a b : Fin 3 → ℝ}

/-- The inertia form is symmetric. -/
lemma boxInertia_comm (ξ η : Space → EuclideanSpace ℝ (Fin 3)) :
    boxInertia ρ a b ξ η = boxInertia ρ a b η ξ := by
  simp only [boxInertia, real_inner_comm]

/-- The inertia of a vector field is nonnegative for a nonnegative mass density. -/
lemma boxInertia_self_nonneg (hρ : ∀ x, 0 ≤ ρ x) (ξ : Space → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ boxInertia ρ a b ξ ξ :=
  integral_nonneg fun _ => mul_nonneg (hρ _) real_inner_self_nonneg

/-- The inertia form is the integral of a continuous function. -/
private lemma integrableOn_inertia (hρ : Continuous ρ) {ξ η : Space → EuclideanSpace ℝ (Fin 3)}
    (hξ : Continuous ξ) (hη : Continuous η) :
    IntegrableOn (fun y => ρ (pointOfCoord y) * ⟪ξ (pointOfCoord y), η (pointOfCoord y)⟫_ℝ)
      (Set.Icc a b) :=
  integrableOn_box (f := fun x => ρ x * ⟪ξ x, η x⟫_ℝ) (hρ.mul (hξ.inner hη)) a b

/-- The inequality `2 r ∫ ρ ξ ⬝ η ≤ ∫ ρ |η|² + r² ∫ ρ |ξ|²`. -/
private lemma two_mul_boxInertia_le (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    {ξ η : Space → EuclideanSpace ℝ (Fin 3)} (hξ : Continuous ξ) (hη : Continuous η) (r : ℝ) :
    2 * r * boxInertia ρ a b ξ η ≤ boxInertia ρ a b η η + r ^ 2 * boxInertia ρ a b ξ ξ := by
  have i1 := integrableOn_inertia (a := a) (b := b) hρ hξ hη
  have i2 := integrableOn_inertia (a := a) (b := b) hρ hη hη
  have i3 := integrableOn_inertia (a := a) (b := b) hρ hξ hξ
  simp only [boxInertia]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i2 (i3.const_mul _)]
  refine integral_mono (i1.const_mul _) (i2.add (i3.const_mul _)) fun y => ?_
  have h1 := mul_nonneg (hρ0 (pointOfCoord y))
    (real_inner_self_nonneg (x := η (pointOfCoord y) - r • ξ (pointOfCoord y)))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, real_inner_comm (ξ (pointOfCoord y))] at h1
  simp only [conj_trivial] at h1
  simp only
  linarith

/-- The time derivative of the inertia form of two fields that depend on time. -/
private lemma hasDerivAt_boxInertia (hρ : ContDiff ℝ 1 ρ)
    {f g : Time → Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 ↿f) (hg : ContDiff ℝ 1 ↿g)
    (t : ℝ) : HasDerivAt (fun t : ℝ => boxInertia ρ a b (f ⟨t⟩) (g ⟨t⟩))
      (boxInertia ρ a b (fun x => ∂ₜ (fun t => f t x) ⟨t⟩) (g ⟨t⟩) +
        boxInertia ρ a b (f ⟨t⟩) (fun x => ∂ₜ (fun t => g t x) ⟨t⟩)) t := by
  have hw : ContDiff ℝ 1 ↿(fun (t : Time) x => ρ x * ⟪f t x, g t x⟫_ℝ) :=
    (hρ.comp contDiff_snd).mul (hf.inner ℝ hg)
  have h1 := deriv_integral_box hw a b
  refine (Time.hasDerivAt_comp_toRealCLE_symm _ t (h1.1 _)).congr_deriv ?_
  have hf' : Continuous ↿(fun t x => ∂ₜ (fun t => f t x) t) :=
    (contDiff_uncurry_time_deriv (n := 0) hf).continuous
  have hg' : Continuous ↿(fun t x => ∂ₜ (fun t => g t x) t) :=
    (contDiff_uncurry_time_deriv (n := 0) hg).continuous
  have hat {h : Time → Space → EuclideanSpace ℝ (Fin 3)} (hh : Continuous ↿h) :
      Continuous (h ⟨t⟩) := hh.comp (by fun_prop : Continuous fun x : Space => ((⟨t⟩ : Time), x))
  rw [h1.2, boxInertia, boxInertia, ← integral_add
    (integrableOn_inertia hρ.continuous (hat hf') (hat hg.continuous))
    (integrableOn_inertia hρ.continuous (hat hf.continuous) (hat hg'))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hd {h : Time → Space → EuclideanSpace ℝ (Fin 3)} (hh : ContDiff ℝ 1 ↿h) :
      DifferentiableAt ℝ (fun t => h t (pointOfCoord y)) ⟨t⟩ :=
    (hh.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero _
  have h2 := ((hd hf).hasFDerivAt.inner ℝ (hd hg).hasFDerivAt).const_mul (ρ (pointOfCoord y))
  simp only [Time.deriv_eq]
  refine (congrArg (fun A => A 1) h2.fderiv).trans ?_
  simp [fderivInnerCLM_apply, mul_add, add_comm]

/-!

## B. The equation of motion

-/

/-- The displacement `ξ` of a plasma with the mass density `ρ` in a box satisfies the linearized
equation of motion `ρ ∂²ξ/∂t² = F ξ` and is tangent to the walls of the box. -/
structure IsLinearizedMotion (𝓕 : FreeSpace) (γ : ℝ) (ρ : Space → ℝ)
    (B J : Space → EuclideanSpace ℝ (Fin 3)) (p : Space → ℝ) (a b : Fin 3 → ℝ)
    (ξ : Time → Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The equation of motion in the box. -/
  motion : ∀ t, ∀ y ∈ Set.Icc a b,
    ρ (pointOfCoord y) • ∂ₜ (fun t => ∂ₜ (fun t => ξ t (pointOfCoord y)) t) t =
      forceOperator 𝓕 γ B J p (ξ t) (pointOfCoord y)
  /-- The displacement is tangent to the walls. -/
  tangent : ∀ t, IsTangentToBox (ξ t) a b
  /-- The displacement has three continuous derivatives in time and space. -/
  contDiff : ContDiff ℝ 3 ↿ξ

namespace IsLinearizedMotion

variable {𝓕 : FreeSpace} {γ : ℝ} {B J : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
  {ξ : Time → Space → EuclideanSpace ℝ (Fin 3)}

/-- The work of the inertial force of the solution at the time `s` on the displacement at the time
`t`. -/
private lemma inertia_eq (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ) (s t : Time) :
    boxInertia ρ a b (ξ t) (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) s) =
      ∫ y in Set.Icc a b,
        ⟪ξ t (pointOfCoord y), forceOperator 𝓕 γ B J p (ξ s) (pointOfCoord y)⟫_ℝ := by
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  simp only [← h.motion s y hy, inner_smul_right]

/-- The potential energy of a solution is `-1/2 ∫ ρ ξ ⬝ ∂²ξ/∂t²`. -/
lemma displacementPotential_eq (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ) (t : Time) :
    displacementPotential 𝓕 γ B J p a b (ξ t) =
      -(1 / 2) * boxInertia ρ a b (ξ t) (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) t) := by
  rw [displacementPotential, h.inertia_eq]

/-- The inertial force at one time does the same work on the displacement at another time as with
the two times exchanged. -/
lemma boxInertia_exchange (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p)
    (hab : a ≤ b) (hBw : IsTangentToBox B a b) (s t : Time) :
    boxInertia ρ a b (ξ t) (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) s) =
      boxInertia ρ a b (ξ s) (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) t) := by
  have hξ := h.contDiff
  have h2 (t : Time) : ContDiff ℝ 2 (ξ t) := (contDiff_fixedTime hξ t).of_le (by norm_num)
  rw [h.inertia_eq, h.inertia_eq]
  exact heq.integral_box_forceOperator_symm hB hp (h2 s) (h2 t) hab hBw (h.tangent s) (h.tangent t)

/-!

## C. The virial and the energy

-/

/-- The derivative of the inertia `∫ ρ |ξ|²` is `2 ∫ ρ ξ ⬝ ∂ξ/∂t`. -/
lemma hasDerivAt_inertia (hρ : ContDiff ℝ 1 ρ) (hξ : ContDiff ℝ 3 ↿ξ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => boxInertia ρ a b (ξ ⟨t⟩) (ξ ⟨t⟩))
      (2 * boxInertia ρ a b (ξ ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩)) t := by
  have h1 : ContDiff ℝ 1 ↿ξ := hξ.of_le (by norm_num)
  refine (hasDerivAt_boxInertia hρ h1 h1 t).congr_deriv ?_
  rw [boxInertia_comm (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩)]
  ring

/-- The derivative of `∫ ρ ξ ⬝ ∂ξ/∂t` along a solution is twice the difference of the kinetic and
the potential energy. -/
lemma hasDerivAt_virial (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ) (hρ : ContDiff ℝ 1 ρ)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => boxInertia ρ a b (ξ ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩))
      (boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) -
        2 * displacementPotential 𝓕 γ B J p a b (ξ ⟨t⟩)) t := by
  have hξ := h.contDiff
  have h1 : ContDiff ℝ 1 ↿ξ := hξ.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 ↿(fun t x => ∂ₜ (fun t => ξ t x) t) :=
    (contDiff_uncurry_time_deriv (n := 2) hξ).of_le (by norm_num)
  refine (hasDerivAt_boxInertia hρ h1 h2 t).congr_deriv ?_
  rw [h.displacementPotential_eq]
  ring

/-- The sum of the kinetic energy and the potential energy of a solution is constant. -/
lemma energy_eq (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ) (heq : IsStaticEquilibrium 𝓕 B J p)
    (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hab : a ≤ b) (hBw : IsTangentToBox B a b)
    (hρ : ContDiff ℝ 1 ρ) (s t : ℝ) :
    boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) / 2 +
        displacementPotential 𝓕 γ B J p a b (ξ ⟨t⟩) =
      boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨s⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨s⟩) / 2 +
        displacementPotential 𝓕 γ B J p a b (ξ ⟨s⟩) := by
  have hξ := h.contDiff
  have h1 : ContDiff ℝ 1 ↿ξ := hξ.of_le (by norm_num)
  have h2 : ContDiff ℝ 2 ↿(fun t x => ∂ₜ (fun t => ξ t x) t) :=
    contDiff_uncurry_time_deriv (n := 2) hξ
  have h2' : ContDiff ℝ 1 ↿(fun t x => ∂ₜ (fun t => ξ t x) t) := h2.of_le (by norm_num)
  have h3 : ContDiff ℝ 1 ↿(fun t x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) t) :=
    contDiff_uncurry_time_deriv (n := 1) h2
  have hconst {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 f) :
      ContDiff ℝ 1 ↿(fun (_ : Time) x => f x) := hf.comp contDiff_snd
  have hex (t : ℝ) : boxInertia ρ a b (ξ ⟨t⟩)
      (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) t) ⟨t⟩) =
      boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩)
        (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) ⟨t⟩) := by
    have e1 := hasDerivAt_boxInertia (a := a) (b := b) hρ
      (hconst (contDiff_fixedTime h1 ⟨t⟩)) h3 t
    have e2 := hasDerivAt_boxInertia (a := a) (b := b) hρ h1
      (hconst (contDiff_fixedTime h3 ⟨t⟩)) t
    have e3 : (fun s : ℝ => boxInertia ρ a b (ξ ⟨t⟩)
        (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) ⟨s⟩)) = fun s : ℝ => boxInertia ρ a b (ξ ⟨s⟩)
          (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) ⟨t⟩) :=
      funext fun s => h.boxInertia_exchange heq hB hp hab hBw ⟨s⟩ ⟨t⟩
    have e4 := e1.unique (e3 ▸ e2)
    have z (c : EuclideanSpace ℝ (Fin 3)) (u : Time) : ∂ₜ (fun _ : Time => c) u = 0 := by
      simp [Time.deriv_eq]
    simpa [z, boxInertia] using e4
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ =>
      boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) / 2 +
        displacementPotential 𝓕 γ B J p a b (ξ ⟨t⟩)) 0 t := by
    simp only [h.displacementPotential_eq]
    refine (((hasDerivAt_boxInertia hρ h2' h2' t).div_const 2).fun_add
      ((hasDerivAt_boxInertia hρ h1 h3 t).const_mul (-(1 / 2)))).congr_deriv ?_
    rw [hex, boxInertia_comm (fun x => ∂ₜ (fun t => ∂ₜ (fun t => ξ t x) t) ⟨t⟩)]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-!

## D. Growth of unstable displacements

-/

/-- A function with a nonnegative derivative for positive times does not fall below its initial
value. -/
private lemma initial_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) : f 0 ≤ f t := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) (fun t h => ?_)
    Set.self_mem_Ici ht ht
  rw [interior_Ici] at h
  rw [(hf t).deriv]
  exact h0 t h.le

/-- A solution that starts at rest from a displacement `ξ₀` has an inertia of at least
`N(ξ₀) - 2 δW(ξ₀) t²`. If the potential energy `δW(ξ₀)` is negative, it grows without bound. -/
lemma quadratic_growth (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hab : a ≤ b)
    (hBw : IsTangentToBox B a b) (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (h0 : ∀ x, ∂ₜ (fun t => ξ t x) ⟨0⟩ = 0) {t : ℝ} (ht : 0 ≤ t) :
    boxInertia ρ a b (ξ ⟨0⟩) (ξ ⟨0⟩) -
        2 * displacementPotential 𝓕 γ B J p a b (ξ ⟨0⟩) * t ^ 2 ≤
      boxInertia ρ a b (ξ ⟨t⟩) (ξ ⟨t⟩) := by
  have hξ := h.contDiff
  set W₀ := displacementPotential 𝓕 γ B J p a b (ξ ⟨0⟩) with hW₀
  have hE (t : ℝ) := h.energy_eq heq hB hp hab hBw hρ 0 t
  have hz : boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨0⟩)
      (fun x => ∂ₜ (fun t => ξ t x) ⟨0⟩) = 0 := by simp [boxInertia, h0]
  have hz' : boxInertia ρ a b (ξ ⟨0⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨0⟩) = 0 := by
    simp [boxInertia, h0]
  have h1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ boxInertia ρ a b (ξ ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) +
      2 * W₀ * t := by
    have h2 := initial_le (fun t => (h.hasDerivAt_virial hρ t).fun_add
      ((hasDerivAt_id' t).const_mul (2 * W₀))) (fun t _ => by
        have h3 := hE t
        have h4 := boxInertia_self_nonneg (a := a) (b := b) hρ0 fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩
        rw [hz] at h3
        linarith) ht
    simpa [hz'] using h2
  have h5 := initial_le (fun t => (hasDerivAt_inertia (a := a) (b := b) hρ hξ t).fun_add
    ((hasDerivAt_pow 2 t).const_mul (2 * W₀))) (fun t ht => by
      have := h1 ht
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linarith) ht
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h5
  linarith

/-- A solution that starts from a displacement `ξ₀` with the velocity `λ ξ₀`, where `0 ≤ λ` and
`λ² N(ξ₀) = -2 δW(ξ₀)`, has an inertia of at least `N(ξ₀) exp (2 λ t)`. -/
lemma exponential_growth (h : IsLinearizedMotion 𝓕 γ ρ B J p a b ξ)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hab : a ≤ b)
    (hBw : IsTangentToBox B a b) (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    {rate : ℝ} (h0 : ∀ x, ∂ₜ (fun t => ξ t x) ⟨0⟩ = rate • ξ ⟨0⟩ x)
    (hrate : rate ^ 2 * boxInertia ρ a b (ξ ⟨0⟩) (ξ ⟨0⟩) =
      -2 * displacementPotential 𝓕 γ B J p a b (ξ ⟨0⟩)) {t : ℝ} (ht : 0 ≤ t) :
    boxInertia ρ a b (ξ ⟨0⟩) (ξ ⟨0⟩) * Real.exp (2 * rate * t) ≤
      boxInertia ρ a b (ξ ⟨t⟩) (ξ ⟨t⟩) := by
  have hξ := h.contDiff
  have hv : boxInertia ρ a b (fun x => ∂ₜ (fun t => ξ t x) ⟨0⟩)
      (fun x => ∂ₜ (fun t => ξ t x) ⟨0⟩) = rate ^ 2 * boxInertia ρ a b (ξ ⟨0⟩) (ξ ⟨0⟩) := by
    simp only [boxInertia, h0, inner_smul_left, inner_smul_right, conj_trivial,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hv' : boxInertia ρ a b (ξ ⟨0⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨0⟩) =
      rate * boxInertia ρ a b (ξ ⟨0⟩) (ξ ⟨0⟩) := by
    simp only [boxInertia, h0, inner_smul_right, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hcξ (t : ℝ) : Continuous (ξ ⟨t⟩) := (contDiff_fixedTime hξ ⟨t⟩).continuous
  have hcξ' (t : ℝ) : Continuous fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩ :=
    (contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 2) hξ) ⟨t⟩).continuous
  have hexp (c t : ℝ) : HasDerivAt (fun t => Real.exp (-(c * t))) (-c * Real.exp (-(c * t))) t :=
    (((hasDerivAt_id' t).const_mul c).fun_neg.exp).congr_deriv (by ring)
  have h1 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ boxInertia ρ a b (ξ ⟨t⟩) (fun x => ∂ₜ (fun t => ξ t x) ⟨t⟩) -
      rate * boxInertia ρ a b (ξ ⟨t⟩) (ξ ⟨t⟩) := by
    have h2 := initial_le (fun t => ((h.hasDerivAt_virial hρ t).fun_sub
      ((hasDerivAt_inertia (a := a) (b := b) hρ hξ t).const_mul rate)).fun_mul
        (hexp (2 * rate) t)) (fun t _ => by
          have h3 := h.energy_eq heq hB hp hab hBw hρ 0 t
          have h4 := two_mul_boxInertia_le (a := a) (b := b) hρ.continuous hρ0 (hcξ t) (hcξ' t) rate
          have h5 := Real.exp_pos (-(2 * rate * t))
          rw [hv] at h3
          have h6 := mul_nonneg (sub_nonneg.mpr h4) h5.le
          nlinarith) ht
    simp only [hv', sub_self, zero_mul] at h2
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  have h7 := initial_le (fun t => (hasDerivAt_inertia (a := a) (b := b) hρ hξ t).fun_mul
    (hexp (2 * rate) t)) (fun t ht => by
      have := mul_nonneg (h1 ht) (Real.exp_pos (-(2 * rate * t))).le
      linarith) ht
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h7
  calc _ ≤ boxInertia ρ a b (ξ ⟨t⟩) (ξ ⟨t⟩) * Real.exp (-(2 * rate * t)) *
        Real.exp (2 * rate * t) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end IsLinearizedMotion

/-- A displacement with negative potential energy has positive inertia if the mass density is
positive. It determines a growth rate `λ > 0` by `λ² N(ξ₀) = -2 δW(ξ₀)`. -/
lemma exists_rate_of_displacementPotential_neg {𝓕 : FreeSpace} {γ : ℝ}
    {B J ξ₀ : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 < ρ x) (hξ₀ : Continuous ξ₀)
    (hneg : displacementPotential 𝓕 γ B J p a b ξ₀ < 0) :
    0 < boxInertia ρ a b ξ₀ ξ₀ ∧ ∃ rate > 0, rate ^ 2 * boxInertia ρ a b ξ₀ ξ₀ =
      -2 * displacementPotential 𝓕 γ B J p a b ξ₀ := by
  have h1 : 0 < boxInertia ρ a b ξ₀ ξ₀ := by
    refine (boxInertia_self_nonneg (fun x => (hρ0 x).le) ξ₀).lt_of_ne' fun h0 => ?_
    rw [boxInertia, integral_eq_zero_iff_of_nonneg
      (fun _ => mul_nonneg (hρ0 _).le real_inner_self_nonneg)
      (integrableOn_inertia hρ hξ₀ hξ₀)] at h0
    have h2 : displacementPotential 𝓕 γ B J p a b ξ₀ = 0 := by
      rw [displacementPotential, integral_eq_zero_of_ae, mul_zero]
      filter_upwards [h0] with y hy
      have h3 : ξ₀ (pointOfCoord y) = 0 :=
        inner_self_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (hρ0 _).ne')
      simp [h3]
    linarith
  refine ⟨h1, √(-2 * displacementPotential 𝓕 γ B J p a b ξ₀ / boxInertia ρ a b ξ₀ ξ₀),
    Real.sqrt_pos.mpr (div_pos (by linarith) h1), ?_⟩
  rw [Real.sq_sqrt (div_pos (by linarith) h1).le, div_mul_cancel₀ _ h1.ne']

/-- The growth of solutions that start from a displacement `ξ₀` with negative potential energy.
There is a rate `λ > 0` such that the inertia of every solution with the initial displacement `ξ₀`
and the initial velocity `λ ξ₀` is at least `N(ξ₀) exp (2 λ t)` with `N(ξ₀) > 0`. The existence of
such a solution is not proved here. It requires that the force `F ξ₀` is tangent to the walls. -/
lemma exponential_growth_of_displacementPotential_neg {𝓕 : FreeSpace} {γ : ℝ}
    {B J ξ₀ : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ}
    (heq : IsStaticEquilibrium 𝓕 B J p) (hB : ContDiff ℝ 2 B) (hp : ContDiff ℝ 2 p) (hab : a ≤ b)
    (hBw : IsTangentToBox B a b) (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ x, 0 < ρ x) (hξ₀ : Continuous ξ₀)
    (hneg : displacementPotential 𝓕 γ B J p a b ξ₀ < 0) :
    0 < boxInertia ρ a b ξ₀ ξ₀ ∧ ∃ rate > 0, ∀ ξ : Time → Space → EuclideanSpace ℝ (Fin 3),
      IsLinearizedMotion 𝓕 γ ρ B J p a b ξ → ξ ⟨0⟩ = ξ₀ →
      (∀ x, ∂ₜ (fun t => ξ t x) ⟨0⟩ = rate • ξ₀ x) → ∀ t : ℝ, 0 ≤ t →
        boxInertia ρ a b ξ₀ ξ₀ * Real.exp (2 * rate * t) ≤ boxInertia ρ a b (ξ ⟨t⟩) (ξ ⟨t⟩) := by
  obtain ⟨h1, rate, hr, h2⟩ :=
    exists_rate_of_displacementPotential_neg hρ.continuous hρ0 hξ₀ hneg
  refine ⟨h1, rate, hr, ?_⟩
  rintro ξ h rfl h0 t ht
  exact h.exponential_growth heq hB hp hab hBw hρ (fun x => (hρ0 x).le) h0 h2 ht

end FluidDynamics
