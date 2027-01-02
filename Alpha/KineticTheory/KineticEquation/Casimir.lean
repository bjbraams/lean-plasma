/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.KineticTheory.KineticEquation.MomentEquations
public import Alpha.SpaceAndTime.Space.Integrals.Box
import Alpha.Mathematics.ForMathlib.ParametricIntegral
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# Conserved integrals of functions of the distribution function

Every function of the distribution function is conserved without collisions.

## i. Overview

Without collisions every function `G(f)` of a distribution function `f` is itself a solution of the
kinetic equation. The integral of `G(f)` over the velocities satisfies an equation of continuity,
and the integral over phase space changes only by the flux through the boundary.

The flux does not contribute in three cases, which are stated separately. The distribution function
vanishes at large distances, it is periodic in space, or particles are reflected specularly at the
walls of a box. The function `G` is continuously differentiable with `G 0 = 0`, and the velocities
are bounded at every time. This excludes the entropy with `G(f) = -f log f`, which is not
differentiable at `f = 0`. For functions `G` that are not differentiable see
`ClassicalMechanics.ChargedParticle.IsVlasovSolution.integral_comp_eq`.

## ii. Key results

- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.casimir_continuity` : The equation of
  continuity for `G(f)`.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.casimir_of_boundedSupport` : Solutions with
  bounded support.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.casimir_of_periodic` : Periodic solutions.
- `ClassicalMechanics.ChargedParticle.IsVlasovSolution.casimir_of_specularReflection` : Solutions
  with specular reflection.

## iii. Table of contents

- A. The density and the flux of a function of the distribution function
- B. Integrals over a box
- C. The equation of continuity and the conservation laws

## iv. References

* D. R. Nicholson, Introduction to Plasma Theory, on the Vlasov equation. [ref: nicholson_1983]
-/

@[expose] public section

open ClassicalMechanics ClassicalMechanics.ChargedParticle
open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory Topology
    KineticTheory.VelocityDistribution

namespace KineticTheory

variable {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ} {G : ℝ → ℝ}

/-!

## A. The density and the flux of a function of the distribution function

-/

/-- A function `G` of a distribution function with bounded velocities has bounded velocities. -/
lemma HasBoundedVelocities.comp (hf : HasBoundedVelocities f R) (hG : ContDiff ℝ 1 G)
    (hG0 : G 0 = 0) : HasBoundedVelocities (fun t x v => G (f t x v)) R where
  contDiff := hG.comp hf.contDiff
  continuous_limit := hf.continuous_limit
  eq_zero t x v hv := by rw [hf.eq_zero t x v hv, hG0]

/-- The density is a continuously differentiable function of time and space. -/
lemma HasBoundedVelocities.contDiff_density (hf : HasBoundedVelocities f R) :
    ContDiff ℝ 1 fun p : Time × Space => density (f p.1 p.2) := by
  have hF : ContDiff ℝ 1 fun q : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
      f q.1.1 q.1.2 q.2 :=
    hf.contDiff.comp (g := ↿f) (f := fun q : (Time × Space) × EuclideanSpace ℝ (Fin 3) =>
      (q.1.1, q.1.2, q.2)) (by fun_prop)
  exact contDiff_integral_of_contDiff_of_isCompact hF
    (fun p => isCompact_closedBall 0 (R p.1 + 1)) fun p =>
      ((continuous_fst.tendsto p).eventually (hf.eventually_eq_zero p.1)).mono fun q hq v hv =>
        hq q.2 v hv

/-- The particle flux is a continuously differentiable function of position. -/
lemma HasBoundedVelocities.contDiff_particleFlux (hf : HasBoundedVelocities f R) (t : Time)
    (i : Fin 3) : ContDiff ℝ 1 fun x => particleFlux (f t x) i := by
  have hF : ContDiff ℝ 1 fun q : Space × EuclideanSpace ℝ (Fin 3) => q.2 i * f t q.1 q.2 :=
    (by fun_prop : ContDiff ℝ 1 fun q : Space × EuclideanSpace ℝ (Fin 3) => q.2 i).mul
      (hf.contDiff.comp (g := ↿f) (f := fun q : Space × EuclideanSpace ℝ (Fin 3) =>
        (t, q.1, q.2)) (by fun_prop))
  exact contDiff_integral_of_contDiff_of_isCompact hF (fun _ => isCompact_closedBall 0 (R t))
    fun _ => .of_forall fun x v hv => by rw [hf.eq_zero t x v (by simpa using hv), mul_zero]

/-!

## B. Integrals over a box

-/

/-- A density that satisfies an equation of continuity has a constant integral over a box if the
fluxes through opposite faces are equal. Here the normal components of the flux `Γ` are compared at
points `y` of the box with the coordinate `y i` replaced by `a i` and `b i`. -/
lemma integral_box_eq_of_continuity {n : Time → Space → ℝ}
    {Γ : Time → Space → EuclideanSpace ℝ (Fin 3)}
    (hn : ContDiff ℝ 1 fun p : Time × Space => n p.1 p.2)
    (hΓ : ∀ t i, ContDiff ℝ 1 fun x => Γ t x i)
    (hc : ∀ t x, ∂ₜ (fun t => n t x) t + (∇ ⬝ Γ t) x = 0) {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (hface : ∀ t i, ∀ y ∈ Set.Icc a b, Γ t (pointOfCoord (Function.update y i (a i))) i =
      Γ t (pointOfCoord (Function.update y i (b i))) i) (t t' : Time) :
    ∫ y in Set.Icc a b, n t (pointOfCoord y) = ∫ y in Set.Icc a b, n t' (pointOfCoord y) := by
  have hF : ContDiff ℝ 1 fun q : Time × (Fin 3 → ℝ) => n q.1 (pointOfCoord q.2) :=
    hn.comp (contDiff_fst.prodMk (contDiff_pointOfCoord.comp contDiff_snd))
  have hd := hasFDerivAt_setIntegral_of_contDiff (μ := volume) hF (isCompact_Icc (a := a) (b := b))
  have hcont (t : Time) : Continuous fun y => (fderiv ℝ (fun q : Time × (Fin 3 → ℝ) =>
      n q.1 (pointOfCoord q.2)) (t, y)).comp (ContinuousLinearMap.inl ℝ Time (Fin 3 → ℝ)) :=
    ((hF.continuous_fderiv one_ne_zero).comp (by fun_prop :
      Continuous fun y : Fin 3 → ℝ => (t, y))).clm_comp continuous_const
  have hdt (t : Time) (y : Fin 3 → ℝ) : (fderiv ℝ (fun q : Time × (Fin 3 → ℝ) =>
      n q.1 (pointOfCoord q.2)) (t, y)).comp (ContinuousLinearMap.inl ℝ Time (Fin 3 → ℝ)) 1 =
        -(∇ ⬝ Γ t) (pointOfCoord y) := by
    have h1 : HasFDerivAt (fun t => n t (pointOfCoord y)) _ t :=
      HasFDerivAt.comp (f := fun t => (t, y)) t
        (hF.differentiable one_ne_zero (t, y)).hasFDerivAt
        ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t))
    have h2 := hc t (pointOfCoord y)
    rw [Time.deriv_eq, h1.fderiv] at h2
    exact eq_neg_of_add_eq_zero_left h2
  refine Time.eq_of_deriv_eq_zero (f := fun t => ∫ y in Set.Icc a b, n t (pointOfCoord y))
    (fun t => (hd t).differentiableAt) (fun t => ?_) t t'
  rw [Time.deriv_eq, (hd t).fderiv,
    ContinuousLinearMap.integral_apply ((hcont t).continuousOn.integrableOn_compact isCompact_Icc)]
  simp only [hdt]
  rw [integral_neg, neg_eq_zero]
  exact integral_box_div_eq_zero (hΓ t) hab (hface t)

/-!

## C. The equation of continuity and the conservation laws

-/

end KineticTheory

namespace ClassicalMechanics.ChargedParticle

open KineticTheory

variable {s : ChargedParticle} {E : ElectricField} {B : MagneticField}
  {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {R : Time → ℝ} {G : ℝ → ℝ}

/-- The equation of continuity for a function `G(f)` of a solution of the Vlasov equation. -/
lemma IsVlasovSolution.casimir_continuity
    (h : s.IsVlasovSolution E B f) (hf : HasBoundedVelocities f R) (hG : ContDiff ℝ 1 G)
    (hG0 : G 0 = 0) (t : Time) (x : Space) :
    ∂ₜ (fun t => ∫ v, G (f t x v)) t + (∇ ⬝ fun x => particleFlux fun v => G (f t x v)) x = 0 := by
  have hc := (h.comp (hG.differentiable one_ne_zero)).continuity
    ((hf.comp hG hG0).hasDecayingVelocities 5) le_rfl t x
  simp only [Pi.zero_apply, integral_zero] at hc
  exact hc

/-- The conservation of the integral of `G(f)` over phase space for solutions of the Vlasov equation
that vanish at the time `t` outside a ball with the radius `L t`, a continuous function of the
time. -/
lemma IsVlasovSolution.casimir_of_boundedSupport
    (h : s.IsVlasovSolution E B f) (hf : HasBoundedVelocities f R)
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0) {L : Time → ℝ} (hLc : Continuous L)
    (hL : ∀ t x v, L t < ‖x‖ → f t x v = 0) (t t' : Time) :
    ∫ x, ∫ v, G (f t x v) = ∫ x, ∫ v, G (f t' x v) := by
  have hGf := hf.comp hG hG0
  have hzero (t : Time) (x : Space) (hx : L t < ‖x‖) : ∀ v, G (f t x v) = 0 := fun v => by
    rw [hL t x v hx, hG0]
  have hnear (t : Time) : ∀ᶠ s in 𝓝 t, ∀ x ∉ Metric.closedBall (0 : Space) (L t + 1),
      density (fun v => G (f s x v)) = 0 := by
    filter_upwards [hLc.continuousAt.eventually_lt_const (lt_add_one (L t))] with s hs x hx
    simp [density, hzero s x (hs.trans (by simpa using hx))]
  have hd (t : Time) := hasFDerivAt_integral_of_contDiff_of_isCompact (μ := volume)
    hGf.contDiff_density (isCompact_closedBall 0 (L t + 1)) (hnear t)
  refine Time.eq_of_deriv_eq_zero (f := fun t => ∫ x, ∫ v, G (f t x v))
    (fun t => (hd t).differentiableAt) (fun t => ?_) t t'
  have h1 := fderiv_integral_apply_of_contDiff_of_isCompact (μ := volume) hGf.contDiff_density
    (isCompact_closedBall 0 (L t + 1)) (hnear t) 1
  rw [Time.deriv_eq]
  refine h1.trans ?_
  have h2 (x : Space) : fderiv ℝ (fun t => density fun v => G (f t x v)) t 1 =
      -∑ i, ∂[i] (fun x => particleFlux (fun v => G (f t x v)) i) x :=
    eq_neg_of_add_eq_zero_left (h.casimir_continuity hf hG hG0 t x)
  simp only [h2]
  have hΓ (i : Fin 3) := hGf.contDiff_particleFlux t i
  have hΓ0 (i : Fin 3) (x : Space) (hx : x ∉ Metric.closedBall (0 : Space) (L t)) :
      particleFlux (fun v => G (f t x v)) i = 0 := by
    simp [particleFlux, hzero t x (by simpa using hx)]
  have hcs (i : Fin 3) : HasCompactSupport fun x => particleFlux (fun v => G (f t x v)) i :=
    HasCompactSupport.intro (isCompact_closedBall 0 (L t)) (hΓ0 i)
  have hi (i : Fin 3) : Integrable fun x =>
      ∂[i] (fun x => particleFlux (fun v => G (f t x v)) i) x := by
    simp only [Space.deriv_eq]
    exact (((hΓ i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hcs i).fderiv_apply ℝ _)
  rw [integral_neg, integral_finsetSum _ fun i _ => hi i, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hpart := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun _ => (1 : ℝ)) (g := fun x => particleFlux (fun v => G (f t x v)) i) (v := basis i)
    (by simp) (by simpa [Space.deriv_eq] using hi i)
    (by simpa using (hΓ i).continuous.integrable_of_hasCompactSupport (hcs i))
    (fun _ _ => by fun_prop) (fun x _ => (hΓ i).differentiable one_ne_zero x)
  simpa [Space.deriv_eq] using hpart

/-- The conservation of the integral of `G(f)` over a cell for solutions of the Vlasov equation that
are periodic in space with the periods `b i - a i` of the cell along the axes. -/
lemma IsVlasovSolution.casimir_of_periodic
    (h : s.IsVlasovSolution E B f) (hf : HasBoundedVelocities f R)
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0) {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (hper : ∀ t x v i, f t (x + (b i - a i) • basis i) v = f t x v) (t t' : Time) :
    ∫ y in Set.Icc a b, ∫ v, G (f t (pointOfCoord y) v) =
      ∫ y in Set.Icc a b, ∫ v, G (f t' (pointOfCoord y) v) := by
  have hGf := hf.comp hG hG0
  refine integral_box_eq_of_continuity hGf.contDiff_density hGf.contDiff_particleFlux
    (h.casimir_continuity hf hG hG0) hab (fun t i y _ => ?_) t t'
  simp only [pointOfCoord_update y i (a i) (b i), hper]

/-- The velocity `v` after specular reflection at a wall with normal in direction `i`. -/
noncomputable def reflectVelocity (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => if j = i then -v j else v j

/-- The reflection of one component of the velocity preserves volume, and applied twice it is the
identity. -/
private lemma measurePreserving_reflectVelocity (i : Fin 3) :
    MeasurePreserving (reflectVelocity i) ∧ Function.Involutive (reflectVelocity i) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun j =>
      if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have he : reflectVelocity i = e := by
    funext v
    ext j
    by_cases hj : j = i <;> simp [reflectVelocity, e, hj]
  refine ⟨he ▸ e.measurePreserving, fun v => ?_⟩
  ext j
  by_cases hj : j = i <;> simp [reflectVelocity, hj]

/-- The flux through a wall vanishes if the distribution function is symmetric under reflection. -/
private lemma particleFlux_eq_zero_of_reflect {g : VelocityDistribution} {i : Fin 3}
    (hg : ∀ v, g (reflectVelocity i v) = g v) : particleFlux g i = 0 := by
  obtain ⟨hm, hi⟩ := measurePreserving_reflectVelocity i
  have h := hm.integral_comp (hm.measurable.measurableEmbedding hi.injective)
    (fun v => v i * g v)
  have hs : ∫ v, (reflectVelocity i v) i * g (reflectVelocity i v) = -∫ v, v i * g v := by
    simp only [hg]
    simp [reflectVelocity, integral_neg]
  rw [hs] at h
  change ∫ v, v i * g v = 0
  linarith

/-- The conservation of the integral of `G(f)` over a box with walls at which particles are
reflected specularly. At a wall with normal in direction `i` the distribution function is the same
for the velocity `v` and the reflected velocity. -/
lemma IsVlasovSolution.casimir_of_specularReflection
    (h : s.IsVlasovSolution E B f) (hf : HasBoundedVelocities f R)
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0) {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (hrefl : ∀ t i, ∀ y ∈ Set.Icc a b, (y i = a i ∨ y i = b i) → ∀ v,
      f t (pointOfCoord y) (reflectVelocity i v) = f t (pointOfCoord y) v) (t t' : Time) :
    ∫ y in Set.Icc a b, ∫ v, G (f t (pointOfCoord y) v) =
      ∫ y in Set.Icc a b, ∫ v, G (f t' (pointOfCoord y) v) := by
  have hGf := hf.comp hG hG0
  have hmem {y : Fin 3 → ℝ} (hy : y ∈ Set.Icc a b) (i : Fin 3) {c : ℝ}
      (hc : c ∈ Set.Icc (a i) (b i)) :
      Function.update y i c ∈ Set.Icc a b := by
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> by_cases hj : j = i
    · subst hj
      simpa using hc.1
    · simpa [hj] using hy.1 j
    · subst hj
      simpa using hc.2
    · simpa [hj] using hy.2 j
  refine integral_box_eq_of_continuity hGf.contDiff_density hGf.contDiff_particleFlux
    (h.casimir_continuity hf hG hG0) hab (fun t i y hy => ?_) t t'
  rw [particleFlux_eq_zero_of_reflect fun v => by
      rw [hrefl t i _ (hmem hy i ⟨le_rfl, hab i⟩) (Or.inl (by simp))],
    particleFlux_eq_zero_of_reflect fun v => by
      rw [hrefl t i _ (hmem hy i ⟨hab i, le_rfl⟩) (Or.inr (by simp))]]

end ClassicalMechanics.ChargedParticle
