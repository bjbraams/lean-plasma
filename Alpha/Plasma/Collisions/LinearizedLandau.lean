/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.MaxwellianRigidity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Alpha.Mathematics.ForMathlib.ParallelIncrementsFamily
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
/-!

# The linearized Landau collision operator

The linear response of Coulomb collisions to small perturbations of Maxwellians.

## i. Overview

Let all species have Maxwellian distribution functions `M_a` at a common temperature and mean
velocity. A perturbed state is described by `f_a = M_a (1 + h_a)`. The velocity-space flux of the
Landau operator is then an exact polynomial of second degree in the perturbation. There is no term
of degree zero, and the linear term contains the difference `∇h_a(v) / m_a - ∇h_b(v') / m_b`.

The weak form of the linearized operator is the bilinear form
`Q(h, k) = -(1/2) ∑ κ_ab ∬ M_a(v) M_b(v') (D h) ⬝ U(v - v') (D k) dv dv'`,
with a sum over all ordered pairs of species. It is symmetric, and `Q(h, h)` is not positive. The
form is considered for continuously differentiable functions for which the integrals converge.

If the graph of the interactions is connected, then `Q(h, h) = 0` holds only for the collision
invariants `h_a(v) = α_a + m_a (β ⬝ v + γ |v|²)`. These form a space of dimension `N + 4` for `N`
species, since the numbers of particles of each species, the three components of the total momentum
and the total energy are conserved.

## ii. Key results

- `Plasma.landauFlux_perturbation` : The flux for perturbed Maxwellians.
- `Plasma.linearizedCollisionForm` : The bilinear form of the linearized operator.
- `Plasma.linearizedCollisionForm_comm` : The form is symmetric.
- `Plasma.linearizedCollisionForm_self_nonpos` : The form is not positive.
- `Plasma.collisionInvariant` : The collision invariants.
- `Plasma.linearizedCollisionForm_self_eq_zero_iff` : The kernel.
- `Plasma.finrank_range_collisionInvariant` : The dimension of the kernel.

## iii. Table of contents

- A. The perturbed flux
- B. The bilinear form
- C. The collision invariants

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* R. Balescu, Transport Processes in Plasmas, volume 1. [ref: balescu_1988]
-/

@[expose] public section

namespace Plasma

open KineticTheory KineticTheory.VelocityDistribution

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Filter Topology

/-!

## A. The perturbed flux

-/

/-- The flux for the distribution functions `M_a (1 + ε h)` and `M_b (1 + ε k)`, where the
Maxwellians have a common temperature and mean velocity. The term of second degree in `ε` is the
remainder of the linearization. -/
lemma landauFlux_perturbation (a b : ChargedParticle) (kB : BoltzmannConstant) {T : Temperature}
    (hT : 0 < (T : ℝ)) {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n') (u : EuclideanSpace ℝ (Fin 3))
    {h k : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : Differentiable ℝ h) (hk : Differentiable ℝ k)
    (ε : ℝ) (v v' : EuclideanSpace ℝ (Fin 3)) :
    landauFlux a b (fun v => maxwellian a.mass kB T n u v * (1 + ε * h v))
        (fun v => maxwellian b.mass kB T n' u v * (1 + ε * k v)) v v' =
      ε • (maxwellian a.mass kB T n u v * maxwellian b.mass kB T n' u v') •
          landauTensor (v - v') (collisionDifference a b h k v v') +
        ε ^ 2 • (maxwellian a.mass kB T n u v * maxwellian b.mass kB T n' u v') •
          landauTensor (v - v') ((k v' / a.mass) • gradient h v - (h v / b.mass) •
            gradient k v') := by
  have hgrad (s : ChargedParticle) {n : ℝ} (hn : 0 < n) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
      (hh : Differentiable ℝ h) (v : EuclideanSpace ℝ (Fin 3)) :
      gradient (fun v => maxwellian s.mass kB T n u v * (1 + ε * h v)) v =
        maxwellian s.mass kB T n u v • (ε • gradient h v +
          (-(s.mass / (kB * T)) * (1 + ε * h v)) • (v - u)) := by
    have hM := s.isAdmissibleDensity_maxwellian kB hT hn u
    have hd : DifferentiableAt ℝ (maxwellian s.mass kB T n u) v :=
      hM.contDiff.differentiable one_ne_zero v
    have h1 : gradient (maxwellian s.mass kB T n u) v = maxwellian s.mass kB T n u v •
        (-(s.mass / (kB * T))) • (v - u) := by
      rw [← s.gradient_log_maxwellian kB hT hn, gradient_log hd (hM.pos v).ne', smul_smul,
        mul_inv_cancel₀ (hM.pos v).ne', one_smul]
    have h2 := (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).mul
      (((hasGradientAt_iff_hasFDerivAt.mp (hh v).hasGradientAt).const_mul ε).const_add 1)
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
    rw [h1]
    ext w
    simp only [toDual_gradient, neg_smul, smul_neg, map_neg, map_smul, map_sub, add_apply,
      smul_apply, smul_eq_mul, neg_apply, sub_apply, toDual_apply_apply, neg_mul, smul_add, map_add,
      add_right_inj, neg_inj]
    ring
  have hU (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
      landauTensor (v - v') (x + c • (v - v')) = landauTensor (v - v') x := by
    rw [map_add, map_smul, landauTensor_apply_self, smul_zero, add_zero]
  rw [landauFlux, hgrad a hn hh, hgrad b hn' hk, collisionDifference, ← map_smul, ← map_smul,
    ← map_smul, ← map_smul, ← map_add]
  rw [← hU (_ + _)
      (-(maxwellian a.mass kB T n u v * maxwellian b.mass kB T n' u v' * (1 + ε * h v) *
    (1 + ε * k v')) / (kB * T))]
  congr 1
  have ha := a.mass_ne_zero
  have hb := b.mass_ne_zero
  have hkT : kB * (T : ℝ) ≠ 0 := (mul_pos kB.val_pos hT).ne'
  have e1 (s : ChargedParticle) (x : ℝ) : x / s.mass * (s.mass / (kB * T)) = x / (kB * T) :=
    div_mul_div_cancel₀ s.mass_ne_zero
  set A := maxwellian a.mass kB T n u v
  set B := maxwellian b.mass kB T n' u v'
  set X := gradient h v
  set Y := gradient k v'
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-!

## B. The bilinear form

-/

variable {ι : Type*} [Fintype ι] (s : ι → ChargedParticle) (κ : ι → ι → ℝ)
  (M : ι → EuclideanSpace ℝ (Fin 3) → ℝ)

/-- The integral expression `Q(h, k)` of the linearized collision operator for a plasma with the
species `s`, the coefficients `κ` and the distribution functions `M`. It is the weak form of the
linearized operator if `κ` is symmetric and the `M a` are Maxwellians with a common temperature and
mean velocity. For arbitrary functions `h` and `k` the integrals need not converge, and the
expression is then not bilinear. The bilinear map on a space of trial functions is
`Plasma.collisionForm`. -/
noncomputable def linearizedCollisionForm (h k : ι → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  -(1 / 2) * ∑ a, ∑ b, κ a b * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    M a p.1 * M b p.2 * ⟪collisionDifference (s a) (s b) (h a) (h b) p.1 p.2,
      landauTensor (p.1 - p.2) (collisionDifference (s a) (s b) (k a) (k b) p.1 p.2)⟫_ℝ

/-- The form of the linearized collision operator is symmetric in `h` and `k`. This follows from the
symmetry of the Landau tensor, and the coefficients `κ` need not be symmetric. -/
lemma linearizedCollisionForm_comm (h k : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    linearizedCollisionForm s κ M h k = linearizedCollisionForm s κ M k h := by
  simp only [linearizedCollisionForm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  funext p
  rw [real_inner_comm, inner_landauTensor_left]

variable {s κ M}

/-- The quadratic form of the linearized collision operator is not positive. -/
lemma linearizedCollisionForm_self_nonpos (hκ : ∀ a b, 0 ≤ κ a b) (hM : ∀ a v, 0 < M a v)
    (h : ι → EuclideanSpace ℝ (Fin 3) → ℝ) : linearizedCollisionForm s κ M h h ≤ 0 := by
  refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hκ a b) (integral_nonneg fun p => ?_))
  exact mul_nonneg (mul_pos (hM _ _) (hM _ _)).le (inner_landauTensor_nonneg _ _)

/-!

## C. The collision invariants

-/

variable (s) in
/-- The family of functions `α_a + m_a (β ⬝ v + γ |v|²)` of the velocity that is given by the
numbers `α_a`, the vector `β` and the number `γ`. -/
noncomputable def collisionInvariant : ((ι → ℝ) × EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ]
    (ι → EuclideanSpace ℝ (Fin 3) → ℝ) where
  toFun x a v := x.1 a + (s a).mass * (⟪x.2.1, v⟫_ℝ + x.2.2 * ‖v‖ ^ 2)
  map_add' x y := by
    funext a v
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
    ring
  map_smul' c x := by
    funext a v
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, real_inner_smul_left,
      RingHom.id_apply]
    ring

omit [Fintype ι] in
/-- The gradient of a collision invariant. -/
lemma gradient_collisionInvariant (x : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) × ℝ) (a : ι)
    (v : EuclideanSpace ℝ (Fin 3)) : gradient (collisionInvariant s x a) v =
      (s a).mass • (x.2.1 + (2 * x.2.2) • v) := by
  have h2 := (innerSL ℝ x.2.1).hasFDerivAt (x := v)
  have h3 := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul x.2.2
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
    ((((h2.add h3).const_mul (s a).mass).const_add (x.1 a)).congr_fderiv ?_))
  ext w
  simp only [smul_add, add_apply, smul_apply, coe_innerSL_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, map_add, map_smul, toDual_apply_apply, add_right_inj, mul_eq_mul_left_iff,
    ChargedParticle.mass_ne_zero, or_false]
  ring

/-- Let the interactions of the species, including those of each species with itself, form a
connected graph. Then the quadratic form of the linearized collision operator vanishes exactly for
the collision invariants. -/
lemma linearizedCollisionForm_self_eq_zero_iff {G : SimpleGraph ι} (hG : G.Connected)
    (hκ : ∀ a b, 0 ≤ κ a b) (hκG : ∀ a b, (a = b ∨ G.Adj a b) → 0 < κ a b)
    (hM : ∀ a v, 0 < M a v) (hMc : ∀ a, Continuous (M a)) {h : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ∀ a, ContDiff ℝ 1 (h a))
    (hint : ∀ a b, Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      M a p.1 * M b p.2 * ⟪collisionDifference (s a) (s b) (h a) (h b) p.1 p.2,
        landauTensor (p.1 - p.2) (collisionDifference (s a) (s b) (h a) (h b) p.1 p.2)⟫_ℝ) :
    linearizedCollisionForm s κ M h h = 0 ↔ h ∈ LinearMap.range (collisionInvariant s) := by
  constructor
  · intro h0
    have hnn (a b : ι) : 0 ≤ κ a b * ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        M a p.1 * M b p.2 * ⟪collisionDifference (s a) (s b) (h a) (h b) p.1 p.2,
          landauTensor (p.1 - p.2) (collisionDifference (s a) (s b) (h a) (h b) p.1 p.2)⟫_ℝ :=
      mul_nonneg (hκ a b) (integral_nonneg fun p =>
        mul_nonneg (mul_pos (hM _ _) (hM _ _)).le (inner_landauTensor_nonneg _ _))
    have h1 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have h2 (a b : ι) := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b).mp h1 a
        (Finset.mem_univ a)) b (Finset.mem_univ b)
    set g : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun a v => (1 / (s a).mass) • gradient (h a) v with hg
    have hgc (a : ι) : Continuous (g a) := by
      have h := (hh a).continuous_gradient one_ne_zero
      simp only [hg]
      fun_prop
    have hpar (a b : ι) (hab : a = b ∨ G.Adj a b) (v w : EuclideanSpace ℝ (Fin 3)) (hvw : v ≠ w) :
        ∃ k : ℝ, g a v - g b w = k • (v - w) :=
      exists_smul_of_integral_eq_zero
        (w := fun p => M a p.1 * M b p.2) (D := fun p => g a p.1 - g b p.2)
        (((hMc a).comp continuous_fst).mul ((hMc b).comp continuous_snd))
        (fun p => mul_pos (hM _ _) (hM _ _))
        (((hgc a).comp continuous_fst).sub ((hgc b).comp continuous_snd)) (hint a b)
        ((mul_eq_zero.mp (h2 a b)).resolve_left (hκG a b hab).ne') hvw
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    obtain ⟨p, c, hpc⟩ := exists_eq_add_smul_of_parallel_increments_family hrank hG
      (fun a v w => hpar a a (Or.inl rfl) v w) fun a b hab v w => hpar a b (Or.inr hab) v w
    refine ⟨(fun a => h a 0, p, c / 2), ?_⟩
    funext a v
    have hgrad (v : EuclideanSpace ℝ (Fin 3)) : gradient (h a) v =
        (s a).mass • p + ((s a).mass * c) • v := by
      have h1 := congrArg (fun x => (s a).mass • x) (hpc a v)
      simp only [hg, smul_smul, smul_add, mul_one_div_cancel (s a).mass_ne_zero, one_smul] at h1
      exact h1
    rw [eq_quadratic_of_gradient ((hh a).differentiable one_ne_zero) hgrad v]
    simp only [collisionInvariant, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left]
    ring
  · rintro ⟨x, rfl⟩
    have hd (a b : ι) (v v' : EuclideanSpace ℝ (Fin 3)) : collisionDifference (s a) (s b)
        (collisionInvariant s x a) (collisionInvariant s x b) v v' = (2 * x.2.2) • (v - v') := by
      rw [collisionDifference, gradient_collisionInvariant, gradient_collisionInvariant, smul_smul,
        smul_smul, one_div_mul_cancel (s a).mass_ne_zero, one_div_mul_cancel (s b).mass_ne_zero,
        one_smul, one_smul, add_sub_add_left_eq_sub, smul_sub]
    simp [linearizedCollisionForm, hd, landauTensor_apply_self]

omit [Fintype ι] in
/-- A collision invariant determines its coefficients. -/
lemma collisionInvariant_injective [Nonempty ι] : Function.Injective (collisionInvariant s) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h (a : ι) (v : EuclideanSpace ℝ (Fin 3)) :
      x.1 a + (s a).mass * (⟪x.2.1, v⟫_ℝ + x.2.2 * ‖v‖ ^ 2) = 0 := congrFun (congrFun hx a) v
  have h1 : x.1 = 0 := by
    funext a
    simpa using h a 0
  have hquad (v : EuclideanSpace ℝ (Fin 3)) : ⟪x.2.1, v⟫_ℝ + x.2.2 * ‖v‖ ^ 2 = 0 := by
    have h2 := h (Classical.arbitrary ι) v
    rw [h1, Pi.zero_apply, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left (s _).mass_ne_zero
  have h3 : x.2.2 = 0 := by
    have hp := hquad (EuclideanSpace.single 0 1)
    have hm := hquad (-EuclideanSpace.single 0 1)
    rw [inner_neg_right, norm_neg] at hm
    have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [he] at hp hm
    linarith
  have h4 : x.2.1 = 0 := by
    have h5 := hquad x.2.1
    rw [h3, zero_mul, add_zero] at h5
    exact inner_self_eq_zero.mp h5
  exact Prod.ext h1 (Prod.ext h4 h3)

/-- The collision invariants of a plasma with `N` species form a space of dimension `N + 4`. -/
lemma finrank_range_collisionInvariant [Nonempty ι] :
    Module.finrank ℝ (LinearMap.range (collisionInvariant s)) = Fintype.card ι + 4 := by
  rw [LinearMap.finrank_range_of_inj collisionInvariant_injective]
  simp

end Plasma
