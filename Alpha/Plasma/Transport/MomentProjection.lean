/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.TrialFunctions
public import Mathlib.Analysis.SpecialFunctions.Exp
import Alpha.Mathematics.ForMathlib.MomentRelaxation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-!

# The equations of Chapman and Enskog and of Grad

The expansion in the collision time and the method of moments agree in lowest order.

## i. Overview

A small ratio `ε` of the collisional to the macroscopic scale multiplies the streaming terms of the
kinetic equation, `ε D f = C(f, f)`, where `C` is the Landau collision operator. The distribution
functions are written as `f_a = M_a (1 + ε h_a)`, where the Maxwellians `M_a` have a common
temperature and mean velocity. Two methods lead to equations for the perturbation `h`.

In the method of Chapman and Enskog the equation is first expanded in `ε`. In lowest order
`D M = C_lin h`, where `C_lin` is the linearized operator. This linear equation is projected:
the solution is sought in a space `U` of trial functions, and the equation is imposed in the weak
form for all test functions in a space `W`. In the method of Grad the moments of the complete
equation are taken first, with the same expansion of `f`. The moment equations contain in addition
`D (M h)`, with the time derivatives of the coefficients of `h`, and the moments of the part of the
collision operator that is quadratic in `h`.

The residual of the moment equation of Grad is `ε` times that of the projected equation of Chapman
and Enskog plus a term of relative order `ε`. The two systems therefore agree if they use the same
trial and test spaces and if the terms of relative order `ε` in the moment equations are omitted.
The moments with the collision invariants contain no collision term. They are the conservation laws,
which serve to eliminate the time derivatives of density, velocity and temperature, and they are the
conditions for solubility of the equation of Chapman and Enskog. If `U` contains no collision
invariant other than zero, then the projected equation with `W = U` has one solution.

With a larger trial space the solution is different, unless the solution in the larger space
already belongs to the smaller one. The collisional dissipation of the solution increases with the
trial space. If the time derivatives in the linearized moment equations are kept, then their
solution approaches that of the equation of Chapman and Enskog on the collisional time scale and
follows it with an error of order `ε`.

There is no magnetic field in this module. The streaming terms enter through the values `G₀` and
`G₁` of `D M` and `D (M h)` at one point in space and time.

## ii. Key results

- `Plasma.sum_landauCollisionRate_perturbation` : The collisional moments for a perturbed
  Maxwellian.
- `Plasma.gradResidual_eq` : The moment equations of Grad as a perturbation of the projected
  equation of Chapman and Enskog.
- `Plasma.isChapmanEnskogSolution_iff_tendsto` : The two systems agree in lowest order.
- `Plasma.isChapmanEnskogSolution_sup_invariantSpace` : Solubility and the conservation laws.
- `Plasma.existsUnique_isChapmanEnskogSolution` : Existence and uniqueness.
- `Plasma.IsChapmanEnskogSolution.eq_iff_mem` : The dependence on the trial space.
- `Plasma.IsChapmanEnskogSolution.dissipation_eq` : The dissipation increases with the trial space.
- `Plasma.gradMoments_relaxation` : The relaxation of the linearized moment equations.

## iii. Table of contents

- A. The collisional moments
- B. The moment equations of Grad
- C. The projected equation of Chapman and Enskog
- D. The comparison of the two systems
- E. The choice of the trial space
- F. Relaxation of the moments

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Balescu, Transport Processes in Plasmas, volume 1. [ref: balescu_1988]
* V. M. Zhdanov, Transport Processes in Multicomponent Plasma. [ref: zhdanov_2002]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics

open KineticTheory KineticTheory.VelocityDistribution

open InnerProductSpace MeasureTheory Filter Topology

variable {ι : Type*} [Fintype ι] (s : ι → ChargedParticle) (κ : ι → ι → ℝ) (kB : BoltzmannConstant)
  {T : Temperature} (hT : 0 < (T : ℝ)) (n : ι → ℝ) (u : EuclideanSpace ℝ (Fin 3))

/-!

## A. The collisional moments

-/

/-- The distribution functions `M_a (1 + ε h_a)` close to Maxwellians with the common temperature
`T` and the common mean velocity `u`. -/
noncomputable def perturbedMaxwellian (T : Temperature) (ε : ℝ) (h : trialSpace ι) (a : ι)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  maxwellian (s a).mass kB T (n a) u v * (1 + ε * h.1 a v)

/-- The moment with the test functions `ψ` of the part of the collision operator that is quadratic
in the perturbation `h`. -/
noncomputable def quadraticCollisionMoment (T : Temperature) (h ψ : trialSpace ι) : ℝ :=
  -(1 / 2) * ∑ a, ∑ b, κ a b * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    maxwellian (s a).mass kB T (n a) u p.1 * maxwellian (s b).mass kB T (n b) u p.2 *
      ⟪collisionDifference (s a) (s b) (ψ.1 a) (ψ.1 b) p.1 p.2,
        landauTensor (p.1 - p.2) ((h.1 b p.2 / (s a).mass) • gradient (h.1 a) p.1 -
          (h.1 a p.1 / (s b).mass) • gradient (h.1 b) p.2)⟫_ℝ

/-- The collisional flux for two perturbed Maxwellians, integrated with a vector function `w` of the
two velocities. The integral is a polynomial of second degree in the perturbation. -/
private lemma integral_inner_flux_perturbation (a b : ChargedParticle) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n')
    (u : EuclideanSpace ℝ (Fin 3)) {h k : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : IsTrialFunction h)
    (hk : IsTrialFunction k) (ε : ℝ)
    {w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : Measurable w) (hwg : HasPolynomialGrowth w) :
    Integrable
        (fun p => ⟪w p, landauFlux a b (fun v => maxwellian a.mass kB T n u v * (1 + ε * h v))
        (fun v => maxwellian b.mass kB T n' u v * (1 + ε * k v)) p.1 p.2⟫_ℝ) ∧
      ∫ p, ⟪w p, landauFlux a b (fun v => maxwellian a.mass kB T n u v * (1 + ε * h v))
        (fun v => maxwellian b.mass kB T n' u v * (1 + ε * k v)) p.1 p.2⟫_ℝ =
      ε * (∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
          ⟪w p, landauTensor (p.1 - p.2) (collisionDifference a b h k p.1 p.2)⟫_ℝ) +
      ε ^ 2 * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
          ⟪w p, landauTensor (p.1 - p.2) ((k p.2 / a.mass) • gradient h p.1 -
            (h p.1 / b.mass) • gradient k p.2)⟫_ℝ := by
  have hXm : Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (k p.2 / a.mass) • gradient h p.1 - (h p.1 / b.mass) • gradient k p.2 := by
    have h1 := (hh.contDiff.continuous_gradient one_ne_zero).measurable
    have h2 := (hk.contDiff.continuous_gradient one_ne_zero).measurable
    have h3 := hh.contDiff.continuous.measurable
    have h4 := hk.contDiff.continuous.measurable
    fun_prop
  have hXg : HasPolynomialGrowth fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (k p.2 / a.mass) • gradient h p.1 - (h p.1 / b.mass) • gradient k p.2 := by
    have h1 := (((HasPolynomialGrowth.const (1 / a.mass)).smul hk.growth.comp_snd).smul
      hh.gradient_growth.comp_fst).add (((HasPolynomialGrowth.const (-(1 / b.mass))).smul
        hh.growth.comp_fst).smul hk.gradient_growth.comp_snd)
    refine (congrArg HasPolynomialGrowth (funext fun p => ?_)).mp h1
    simp only [smul_eq_mul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring
  have hi₁ := (integrable_maxwellian_mul_inner_landauTensor a b kB n n' u hT hw
    (measurable_collisionDifference a b hh hk) hwg
    (hasPolynomialGrowth_collisionDifference a b hh hk)).const_mul ε
  have hi₂ := (integrable_maxwellian_mul_inner_landauTensor a b kB n n' u hT hw hXm hwg
    hXg).const_mul (ε ^ 2)
  have hinner (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      ⟪w p, landauFlux a b (fun v => maxwellian a.mass kB T n u v * (1 + ε * h v))
        (fun v => maxwellian b.mass kB T n' u v * (1 + ε * k v)) p.1 p.2⟫_ℝ =
      ε * (maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
          ⟪w p, landauTensor (p.1 - p.2) (collisionDifference a b h k p.1 p.2)⟫_ℝ) +
        ε ^ 2 * (maxwellian a.mass kB T n u p.1 * maxwellian b.mass kB T n' u p.2 *
          ⟪w p, landauTensor (p.1 - p.2) ((k p.2 / a.mass) • gradient h p.1 -
            (h p.1 / b.mass) • gradient k p.2)⟫_ℝ) := by
    rw [landauFlux_perturbation a b kB hT hn hn' u (hh.contDiff.differentiable one_ne_zero)
      (hk.contDiff.differentiable one_ne_zero)]
    simp only [inner_add_right, real_inner_smul_right]
  rw [funext hinner]
  exact ⟨hi₁.add hi₂, (integral_add hi₁ hi₂).trans
    (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))⟩

include hT in
/-- The moments of the Landau collision operator for perturbed Maxwellians are the sum of a term of
first order, with the form of the linearized operator, and a term of second order. -/
lemma sum_landauCollisionRate_perturbation (hn : ∀ a, 0 < n a) (hκ : ∀ a b, κ a b = κ b a)
    (ε : ℝ) (h ψ : trialSpace ι) :
    ∑ a, ∑ b, landauCollisionRate (s a) (s b) (κ a b) (perturbedMaxwellian s kB n u T ε h a)
        (perturbedMaxwellian s kB n u T ε h b) (ψ.1 a) =
      ε * collisionForm s κ kB hT n u h ψ +
        ε ^ 2 * quadraticCollisionMoment s κ kB n u T h ψ := by
  have hψm (a : ι) : Measurable fun v => (1 / (s a).mass) • gradient (ψ.1 a) v := by
    have h1 := ((ψ.2 a).contDiff.continuous_gradient one_ne_zero).measurable
    fun_prop
  have hψg (a : ι) : HasPolynomialGrowth fun v => (1 / (s a).mass) • gradient (ψ.1 a) v :=
    (HasPolynomialGrowth.const _).smul (ψ.2 a).gradient_growth
  have key (a b : ι) := (integral_inner_flux_perturbation (s a) (s b) kB hT (hn a) (hn b) u
    (h.2 a) (h.2 b) ε (measurable_collisionDifference (s a) (s b) (ψ.2 a) (ψ.2 b))
    (hasPolynomialGrowth_collisionDifference (s a) (s b) (ψ.2 a) (ψ.2 b))).2
  rw [sum_landauCollisionRate s hκ (f := perturbedMaxwellian s kB n u T ε h) (h := ψ.1)
    (fun a b => (integral_inner_flux_perturbation (s a) (s b) kB hT (hn a) (hn b) u (h.2 a) (h.2 b)
      ε ((hψm a).comp measurable_fst) (hψg a).comp_fst).1)
    (fun a b => (integral_inner_flux_perturbation (s a) (s b) kB hT (hn a) (hn b) u (h.2 a) (h.2 b)
      ε ((hψm b).comp measurable_snd) (hψg b).comp_snd).1),
    collisionForm_comm, collisionForm_apply, linearizedCollisionForm, quadraticCollisionMoment]
  refine (congrArg (-(1 / 2) * ·) (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => congrArg (κ a b * ·) (key a b))).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

/-!

## B. The moment equations of Grad

-/

/-- The moment `∑ ∫ ψ_a g_a dv` of a family of functions of the velocity. -/
noncomputable def velocityMoment (g : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (ψ : trialSpace ι) : ℝ :=
  ∑ a, ∫ v, ψ.1 a v * g a v

/-- The moments as a linear function of the test function, if all integrals converge. -/
noncomputable def velocityMomentMap {g : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ∀ ψ : trialSpace ι, ∀ a, Integrable fun v => ψ.1 a v * g a v) : trialSpace ι →ₗ[ℝ] ℝ where
  toFun := velocityMoment g
  map_add' x y := by
    rw [velocityMoment, velocityMoment, velocityMoment, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (hg x a) (hg y a)]
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
  map_smul' c x := by
    rw [velocityMoment, velocityMoment, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The residual of the moment with the test functions `ψ` of the kinetic equation
`D f = C(f, f) / ε` for the distribution functions `f = M (1 + ε h)`. Here `G₀` and `G₁` are the
values of the streaming terms `D M` and `D (M h)`. -/
noncomputable def gradResidual (T : Temperature) (ε : ℝ)
    (G₀ G₁ : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (h ψ : trialSpace ι) : ℝ :=
  velocityMoment (fun a v => G₀ a v + ε * G₁ a v) ψ -
    ε⁻¹ * ∑ a, ∑ b, landauCollisionRate (s a) (s b) (κ a b) (perturbedMaxwellian s kB n u T ε h a)
      (perturbedMaxwellian s kB n u T ε h b) (ψ.1 a)

variable {G₀ G₁ : ι → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The moment equation of Grad is the projected equation of Chapman and Enskog plus a remainder of
first order in `ε`. The remainder contains the streaming of the perturbation and the collisional
moments of second degree. -/
lemma gradResidual_eq (hn : ∀ a, 0 < n a) (hκ : ∀ a b, κ a b = κ b a) {ε : ℝ} (hε : ε ≠ 0)
    (h ψ : trialSpace ι) (h₀ : ∀ a, Integrable fun v => ψ.1 a v * G₀ a v)
    (h₁ : ∀ a, Integrable fun v => ψ.1 a v * G₁ a v) :
    gradResidual s κ kB n u T ε G₀ G₁ h ψ =
      (velocityMoment G₀ ψ - collisionForm s κ kB hT n u h ψ) +
        ε * (velocityMoment G₁ ψ - quadraticCollisionMoment s κ kB n u T h ψ) := by
  have h2 : velocityMoment (fun a v => G₀ a v + ε * G₁ a v) ψ =
      velocityMoment G₀ ψ + ε * velocityMoment G₁ ψ := by
    simp only [velocityMoment, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul, ← integral_add (h₀ a) ((h₁ a).const_mul ε)]
    congr 1
    funext v
    ring
  rw [gradResidual, h2, sum_landauCollisionRate_perturbation s κ kB hT n u hn hκ]
  field_simp
  ring

/-!

## C. The projected equation of Chapman and Enskog

-/

/-- The function `h` belongs to the trial space `U` and satisfies the equation of Chapman and Enskog
`C_lin h = G₀` in the weak form for all test functions in `W`. -/
def IsChapmanEnskogSolution (G₀ : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U W : Submodule ℝ (trialSpace ι)) (h : trialSpace ι) : Prop :=
  h ∈ U ∧ ∀ ψ ∈ W, collisionForm s κ kB hT n u h ψ = velocityMoment G₀ ψ

variable {κ n}

/-- If the test functions span the space `W`, then it is sufficient to impose the equation for these
functions. The projected equation depends on the space and not on the choice of the basis. -/
lemma isChapmanEnskogSolution_span_iff {J : Type*} {φ : J → trialSpace ι}
    {U : Submodule ℝ (trialSpace ι)} {h : trialSpace ι}
    (h₀ : ∀ ψ : trialSpace ι, ∀ a, Integrable fun v => ψ.1 a v * G₀ a v) :
    IsChapmanEnskogSolution s κ kB hT n u G₀ U (Submodule.span ℝ (Set.range φ)) h ↔
      h ∈ U ∧ ∀ j, collisionForm s κ kB hT n u h (φ j) = velocityMoment G₀ (φ j) := by
  refine and_congr_right fun _ => ⟨fun H j => H _ (Submodule.subset_span ⟨j, rfl⟩), fun H => ?_⟩
  have h1 : Submodule.span ℝ (Set.range φ) ≤
      LinearMap.eqLocus (collisionForm s κ kB hT n u h) (velocityMomentMap h₀) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact H j
  exact fun ψ hψ => h1 hψ

/-- The moment of the streaming terms with the solution is its collisional form. -/
lemma IsChapmanEnskogSolution.self {U : Submodule ℝ (trialSpace ι)} {h : trialSpace ι}
    (H : IsChapmanEnskogSolution s κ kB hT n u G₀ U U h) :
    collisionForm s κ kB hT n u h h = velocityMoment G₀ h := H.2 h H.1

/-- The equation holds for the collision invariants as additional test functions if and only if
their moments of the streaming terms vanish. These conditions are the conservation laws in lowest
order. -/
lemma isChapmanEnskogSolution_sup_invariantSpace {U W : Submodule ℝ (trialSpace ι)}
    {h : trialSpace ι} (h₀ : ∀ ψ : trialSpace ι, ∀ a, Integrable fun v => ψ.1 a v * G₀ a v) :
    IsChapmanEnskogSolution s κ kB hT n u G₀ U (W ⊔ invariantSpace s) h ↔
      IsChapmanEnskogSolution s κ kB hT n u G₀ U W h ∧
        ∀ ψ ∈ invariantSpace s, velocityMoment G₀ ψ = 0 := by
  constructor
  · intro H
    refine ⟨⟨H.1, fun ψ hψ => H.2 ψ (Submodule.mem_sup_left hψ)⟩, fun ψ hψ => ?_⟩
    rw [← H.2 ψ (Submodule.mem_sup_right hψ), collisionForm_invariant s κ kB hT n u hψ]
  · rintro ⟨H, H0⟩
    refine ⟨H.1, ?_⟩
    have h1 : W ⊔ invariantSpace s ≤
        LinearMap.eqLocus (collisionForm s κ kB hT n u h) (velocityMomentMap h₀) := by
      refine sup_le (fun ψ hψ => H.2 ψ hψ) fun ψ hψ => ?_
      exact (collisionForm_invariant s κ kB hT n u hψ h).trans (H0 ψ hψ).symm
    exact fun ψ hψ => h1 hψ

/-- Let the trial functions be orthogonal to the collision invariants, so that the perturbation does
not contribute to the densities, the total momentum and the total energy. Then the trial space does
not contain a collision invariant other than zero. -/
lemma disjoint_invariantSpace (hn : ∀ a, 0 < n a) {U : Submodule ℝ (trialSpace ι)}
    (hU : ∀ h ∈ U, ∀ ψ ∈ invariantSpace s, velocityPairing s kB hT n u h ψ = 0) :
    Disjoint U (invariantSpace s) := by
  rw [Submodule.disjoint_def]
  intro h hh hi
  by_contra h0
  exact (velocityPairing_self_pos s kB hT u hn h0).ne' (hU h hh h hi)

/-- A bilinear form whose quadratic form has no zeros in a subspace of finite dimension represents
every linear function on this subspace. -/
private lemma existsUnique_of_form {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) (U : Submodule ℝ V) [FiniteDimensional ℝ U]
    (hB : ∀ h ∈ U, B h h = 0 → h = 0) : ∃! h, h ∈ U ∧ ∀ ψ ∈ U, B h ψ = f ψ := by
  set L : U →ₗ[ℝ] Module.Dual ℝ U := B.domRestrict₁₂ U U with hL
  have hinj : Function.Injective L :=
    (injective_iff_map_eq_zero _).mpr fun h hh =>
      Subtype.ext (hB h.1 h.2 (LinearMap.congr_fun hh h))
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  obtain ⟨h, hh, huniq⟩ := hbij.existsUnique (f.domRestrict U)
  refine ⟨h.1, ⟨h.2, fun ψ hψ => LinearMap.congr_fun hh ⟨ψ, hψ⟩⟩, fun k hk => ?_⟩
  exact congrArg Subtype.val (huniq ⟨k, hk.1⟩ (LinearMap.ext fun ψ => hk.2 ψ.1 ψ.2))

section Solution

variable {G : SimpleGraph ι} (hG : G.Connected) (hn : ∀ a, 0 < n a) (hκ : ∀ a b, 0 ≤ κ a b)
  (hκG : ∀ a b, (a = b ∨ G.Adj a b) → 0 < κ a b)

include hG hn hκ hκG

/-- For a trial space of finite dimension without collision invariants the projected equation, with
the same trial and test functions, has exactly one solution. -/
lemma existsUnique_isChapmanEnskogSolution {U : Submodule ℝ (trialSpace ι)}
    [FiniteDimensional ℝ U] (hU : Disjoint U (invariantSpace s))
    (h₀ : ∀ ψ : trialSpace ι, ∀ a, Integrable fun v => ψ.1 a v * G₀ a v) :
    ∃! h, IsChapmanEnskogSolution s κ kB hT n u G₀ U U h :=
  existsUnique_of_form (collisionForm s κ kB hT n u) (velocityMomentMap h₀) U fun h hh h1 =>
    (Submodule.disjoint_def.mp hU) h hh
      ((collisionForm_self_eq_zero_iff s kB hT u hG hn hκ hκG h).mp h1)

/-!

## D. The comparison of the two systems

-/

omit hG hκ hκG in
/-- Let the two methods use the same trial and test spaces. A perturbation satisfies the moment
equations of Grad in lowest order in `ε` if and only if it satisfies the projected equation of
Chapman and Enskog. -/
lemma isChapmanEnskogSolution_iff_tendsto (hκs : ∀ a b, κ a b = κ b a)
    {U W : Submodule ℝ (trialSpace ι)} {h : trialSpace ι} (hh : h ∈ U)
    (h₀ : ∀ ψ : trialSpace ι, ∀ a, Integrable fun v => ψ.1 a v * G₀ a v)
    (h₁ : ∀ ψ : trialSpace ι, ∀ a, Integrable fun v => ψ.1 a v * G₁ a v) :
    IsChapmanEnskogSolution s κ kB hT n u G₀ U W h ↔ ∀ ψ ∈ W,
      Tendsto (fun ε => gradResidual s κ kB n u T ε G₀ G₁ h ψ) (𝓝[≠] 0) (𝓝 0) := by
  have h2 (ψ : trialSpace ι) :
      Tendsto (fun ε => gradResidual s κ kB n u T ε G₀ G₁ h ψ) (𝓝[≠] 0)
        (𝓝 (velocityMoment G₀ ψ - collisionForm s κ kB hT n u h ψ)) := by
    have h3 : Tendsto (fun ε : ℝ => (velocityMoment G₀ ψ - collisionForm s κ kB hT n u h ψ) +
        ε * (velocityMoment G₁ ψ - quadraticCollisionMoment s κ kB n u T h ψ)) (𝓝[≠] 0)
        (𝓝 ((velocityMoment G₀ ψ - collisionForm s κ kB hT n u h ψ) +
          0 * (velocityMoment G₁ ψ - quadraticCollisionMoment s κ kB n u T h ψ))) :=
      ((tendsto_id.mul_const _).const_add _).mono_left nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (gradResidual_eq s κ kB hT n u hn hκs hε h ψ (h₀ ψ) (h₁ ψ)).symm
  constructor
  · intro H ψ hψ
    have h3 := h2 ψ
    rwa [H.2 ψ hψ, sub_self] at h3
  · intro H
    exact ⟨hh, fun ψ hψ => (sub_eq_zero.mp (tendsto_nhds_unique (h2 ψ) (H ψ hψ))).symm⟩

/-!

## E. The choice of the trial space

-/

/-- The solution in a smaller trial space is the solution in a larger one if and only if the latter
belongs to the smaller space. -/
lemma IsChapmanEnskogSolution.eq_iff_mem {U₁ U₂ : Submodule ℝ (trialSpace ι)} (hU : U₁ ≤ U₂)
    (hd : Disjoint U₁ (invariantSpace s)) {h₁ h₂ : trialSpace ι}
    (H₁ : IsChapmanEnskogSolution s κ kB hT n u G₀ U₁ U₁ h₁)
    (H₂ : IsChapmanEnskogSolution s κ kB hT n u G₀ U₂ U₂ h₂) : h₁ = h₂ ↔ h₂ ∈ U₁ := by
  refine ⟨fun h => h ▸ H₁.1, fun h => sub_eq_zero.mp ?_⟩
  have h3 : h₁ - h₂ ∈ U₁ := U₁.sub_mem H₁.1 h
  refine (Submodule.disjoint_def.mp hd) _ h3
    ((collisionForm_self_eq_zero_iff s kB hT u hG hn hκ hκG _).mp ?_)
  rw [map_sub (collisionForm s κ kB hT n u), LinearMap.sub_apply, H₁.2 _ h3, H₂.2 _ (hU h3),
    sub_self]

omit hG hn hκ hκG in
/-- The dissipation `-Q(h, h)` of the solution in a larger trial space is that in the smaller space
plus the dissipation of the difference, which is not negative. -/
lemma IsChapmanEnskogSolution.dissipation_eq {U₁ U₂ : Submodule ℝ (trialSpace ι)} (hU : U₁ ≤ U₂)
    {h₁ h₂ : trialSpace ι} (H₁ : IsChapmanEnskogSolution s κ kB hT n u G₀ U₁ U₁ h₁)
    (H₂ : IsChapmanEnskogSolution s κ kB hT n u G₀ U₂ U₂ h₂) :
    -collisionForm s κ kB hT n u h₂ h₂ = -collisionForm s κ kB hT n u h₁ h₁ +
      -collisionForm s κ kB hT n u (h₂ - h₁) (h₂ - h₁) := by
  have h3 : collisionForm s κ kB hT n u h₂ h₁ = collisionForm s κ kB hT n u h₁ h₁ := by
    rw [H₁.2 _ H₁.1, H₂.2 _ (hU H₁.1)]
  simp only [map_sub, LinearMap.sub_apply, h3, collisionForm_comm s κ kB hT n u h₁ h₂]
  ring

omit hG hκG in
/-- The dissipation does not decrease when the trial space is enlarged. -/
lemma IsChapmanEnskogSolution.dissipation_le {U₁ U₂ : Submodule ℝ (trialSpace ι)} (hU : U₁ ≤ U₂)
    {h₁ h₂ : trialSpace ι} (H₁ : IsChapmanEnskogSolution s κ kB hT n u G₀ U₁ U₁ h₁)
    (H₂ : IsChapmanEnskogSolution s κ kB hT n u G₀ U₂ U₂ h₂) :
    -collisionForm s κ kB hT n u h₁ h₁ ≤ -collisionForm s κ kB hT n u h₂ h₂ := by
  rw [H₁.dissipation_eq s kB hT u hU H₂]
  linarith [collisionForm_self_nonpos s kB hT u hn hκ (h₂ - h₁)]

/-!

## F. Relaxation of the moments

-/

omit [Fintype ι] hG hn hκ hκG in
/-- The matrix of a bilinear form for a finite family of trial functions as a linear map. -/
private lemma exists_matrixMap {J : Type*} [Fintype J]
    (B : trialSpace ι →ₗ[ℝ] trialSpace ι →ₗ[ℝ] ℝ) (φ : J → trialSpace ι) :
    ∃ A : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J, (∀ x i, A x i = B (∑ j, x j • φ j) (φ i)) ∧
      ∀ x y, ⟪y, A x⟫_ℝ = B (∑ j, x j • φ j) (∑ j, y j • φ j) := by
  let A : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J :=
    { toFun := fun x => WithLp.toLp 2 fun i => B (∑ j, x j • φ j) (φ i)
      map_add' := fun x y => by
        ext i
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp [mul_smul, ← Finset.smul_sum] }
  have hA (x : EuclideanSpace ℝ J) (i : J) : A x i = B (∑ j, x j • φ j) (φ i) := rfl
  refine ⟨A, hA, fun x y => ?_⟩
  simp only [PiLp.inner_apply, hA, map_sum (B _), map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The linearized moment equations with the time derivatives of the moments, for perturbations
`h(t) = ∑ c_j(t) φ_j`, are compared with the equation of Chapman and Enskog at the same time, with
the solution `∑ x_j(t) φ_j`. There is a positive rate `l` such that the quadratic form
`velocityPairing` of the difference decays as `exp (-l t / ε)` up to a remainder of order `ε²`. The
norm that belongs to this form then decays at least as `exp (-l t / (2 ε))` up to a remainder of
order `ε`. The rate `l` depends on the trial functions, the species, the collision coefficients and
the density, temperature and mean velocity of the Maxwellians. It does not depend on `ε`, on the
source `G₀` or on the solutions. The number `K` bounds the rate of change of the solution of the
equation of Chapman and Enskog. -/
lemma gradMoments_relaxation {J : Type*} [Fintype J] {φ : J → trialSpace ι}
    (hφ : LinearIndependent ℝ φ)
    (hd : Disjoint (Submodule.span ℝ (Set.range φ)) (invariantSpace s)) :
    ∃ l, 0 < l ∧ ∀ (ε K : ℝ) (c c' x x' : ℝ → EuclideanSpace ℝ J)
      (G₀ : ℝ → ι → EuclideanSpace ℝ (Fin 3) → ℝ), 0 < ε →
      (∀ t, 0 ≤ t → HasDerivAt c (c' t) t) → (∀ t, 0 ≤ t → HasDerivAt x (x' t) t) →
      (∀ t, 0 ≤ t → ∀ i, ε * velocityPairing s kB hT n u (∑ j, c' t j • φ j) (φ i) =
        collisionForm s κ kB hT n u (∑ j, c t j • φ j) (φ i) - velocityMoment (G₀ t) (φ i)) →
      (∀ t, 0 ≤ t → ∀ i, collisionForm s κ kB hT n u (∑ j, x t j • φ j) (φ i) =
        velocityMoment (G₀ t) (φ i)) →
      (∀ t, 0 ≤ t → velocityPairing s kB hT n u (∑ j, x' t j • φ j) (∑ j, x' t j • φ j) ≤ K ^ 2) →
      ∀ t, 0 ≤ t → velocityPairing s kB hT n u (∑ j, (c t j - x t j) • φ j)
          (∑ j, (c t j - x t j) • φ j) ≤
        velocityPairing s kB hT n u (∑ j, (c 0 j - x 0 j) • φ j) (∑ j, (c 0 j - x 0 j) • φ j) *
          Real.exp (-(l / ε * t)) + (ε * K / l) ^ 2 := by
  obtain ⟨A, hA, hAi⟩ := exists_matrixMap (-collisionForm s κ kB hT n u) φ
  obtain ⟨W, hW, hWi⟩ := exists_matrixMap (velocityPairing s kB hT n u) φ
  have hApos (y : EuclideanSpace ℝ J) (hy : y ≠ 0) : 0 < ⟪y, A y⟫_ℝ := by
    rw [hAi, LinearMap.neg_apply, LinearMap.neg_apply, neg_pos]
    refine (collisionForm_self_nonpos s kB hT u hn hκ _).lt_of_ne fun h0 => hy ?_
    have h1 := (Submodule.disjoint_def.mp hd) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (y j) (Submodule.subset_span ⟨j, rfl⟩))
      ((collisionForm_self_eq_zero_iff s kB hT u hG hn hκ hκG _).mp h0)
    ext j
    exact Fintype.linearIndependent_iff.mp hφ _ h1 j
  obtain ⟨l, hl, hlA⟩ := exists_pos_mul_inner_le hApos W
  refine ⟨l, hl, fun ε K c c' x x' G₀ hε hc hx hode hstat hK t ht => ?_⟩
  have hnn (h : trialSpace ι) : 0 ≤ velocityPairing s kB hT n u h h := by
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · exact (velocityPairing_self_pos s kB hT u hn h0).le
  have h1 := inner_sub_response_le (M := 0) (W := W) (A := A) hε hl
    (fun x y => by rw [real_inner_comm, hWi, hWi, velocityPairing_comm])
    (fun y => by rw [hWi]; exact hnn _) hlA (fun x y => by simp) hc hx
    (b := fun t => A (x t)) (K := K)
    (fun t ht => by
      ext i
      simp only [add_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hA, hW,
        LinearMap.neg_apply, hode t ht i, hstat t ht i]
      ring)
    (fun t _ => by rw [add_zero]) (fun t ht => by rw [hWi]; exact hK t ht) ht
  simpa only [hWi, PiLp.sub_apply] using h1

end Solution

end Plasma
