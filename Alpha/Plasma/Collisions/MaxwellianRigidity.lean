/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Collisions.EntropyProduction
public import Alpha.Plasma.Species.ThermalGyroradius
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Alpha.Mathematics.ForMathlib.ParallelIncrementsFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
/-!

# Distribution functions without entropy production

Only Maxwellians with common temperature and mean velocity produce no entropy.

## i. Overview

Coulomb collisions of two particles with velocities `v` and `v'` produce no entropy if the
difference of `∇log f_a(v) / m_a` and `∇log f_b(v') / m_b` is parallel to `v - v'`. The entropy
production is the integral of a nonnegative density, so that it vanishes only if this holds for all
pairs of velocities.

A family of vector fields whose differences have this property consists of copies of one affine map
of the velocity. It follows that `log f_a` is a quadratic function of the velocity. If the density
of the particles is finite, then every distribution function is a Maxwellian, and all species have
the same temperature and the same mean velocity. Their densities are independent. It is not
necessary that each pair of species interacts. It suffices that the graph of the interactions is
connected, and that each species collides with itself.

The results concern the dependence on the velocity at one position and time. The entropy of a
spatially varying local Maxwellian does not increase by collisions, but such a state is in general
not stationary.

## ii. Key results

- `Plasma.exists_smul_of_integral_eq_zero` : The meaning of a vanishing entropy production.
- `Plasma.exists_maxwellian_of_entropyProduction_eq_zero` : The case of several species.
- `Plasma.eq_maxwellian_of_entropyProduction_eq_zero` : The case of one species.
- `Plasma.entropyProduction_maxwellian` : Maxwellians at a common temperature and mean velocity
  produce no entropy.

## iii. Table of contents

- A. Pairs of velocities
- B. Finite density
- C. Maxwellian distribution functions

## iv. References

* C. Villani, A review of mathematical topics in collisional kinetic theory.
  [ref: villani_2002]
-/

@[expose] public section

namespace Plasma

open KineticTheory KineticTheory.VelocityDistribution

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open InnerProductSpace MeasureTheory Filter Topology

/-!

## A. Pairs of velocities

-/

/-- If the integral of the density of entropy production vanishes, then the difference of the
gradients is parallel to the relative velocity for all pairs of velocities. Here `w` is a positive
weight and `D` is the difference of the gradients. -/
lemma exists_smul_of_integral_eq_zero
    {w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : Continuous w) (hpos : ∀ p, 0 < w p) (hD : Continuous D)
    (hint : Integrable fun p => w p * ⟪D p, landauTensor (p.1 - p.2) (D p)⟫_ℝ)
    (h0 : ∫ p, w p * ⟪D p, landauTensor (p.1 - p.2) (D p)⟫_ℝ = 0)
    {v v' : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ v') :
    ∃ k : ℝ, D (v, v') = k • (v - v') := by
  have hnn (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      0 ≤ w p * ⟪D p, landauTensor (p.1 - p.2) (D p)⟫_ℝ :=
    mul_nonneg (hpos p).le (inner_landauTensor_nonneg _ _)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
  set O : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := {p | p.1 - p.2 ≠ 0} with hO
  have hOo : IsOpen O := isOpen_ne_fun (by fun_prop) continuous_const
  have hcont : ContinuousOn (fun p => w p * ⟪D p, landauTensor (p.1 - p.2) (D p)⟫_ℝ) O := by
    simp only [landauTensor_apply]
    have hg : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        ‖p.1 - p.2‖) O := by fun_prop
    have hg0 : ∀ p ∈ O, ‖p.1 - p.2‖ ≠ 0 := fun p hp => norm_ne_zero_iff.mpr hp
    refine hw.continuousOn.mul (hD.continuousOn.inner ((hg.inv₀ hg0).smul (hD.continuousOn.sub
      (ContinuousOn.smul (ContinuousOn.div ?_ (hg.pow 2) fun p hp => pow_ne_zero 2 (hg0 p hp))
        ?_))))
    · fun_prop
    · fun_prop
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae hae) hOo hcont
    continuousOn_const
  have hvO : (v, v') ∈ O := sub_ne_zero.mpr hv
  have h1 := (mul_eq_zero.mp (heq hvO)).resolve_left (hpos _).ne'
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    ((inner_landauTensor_eq_zero_iff (sub_ne_zero.mpr hv) _).mp h1)
  exact ⟨k, hk.symm⟩

/-!

## B. Finite density

-/

/-- A function whose gradient is an affine function of the argument is quadratic. -/
lemma eq_quadratic_of_gradient {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Differentiable ℝ g)
    {q : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (h : ∀ v, gradient g v = q + c • v)
    (v : EuclideanSpace ℝ (Fin 3)) : g v = g 0 + ⟪q, v⟫_ℝ + c / 2 * ‖v‖ ^ 2 := by
  have hd (v : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun v => g v - (⟪q, v⟫_ℝ + c / 2 * ‖v‖ ^ 2)) (0 : _ →L[ℝ] ℝ) v := by
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hg v).hasGradientAt
    have h2 := (innerSL ℝ q).hasFDerivAt (x := v)
    have h3 := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (c / 2))
    refine (h1.sub (h2.add h3)).congr_fderiv ?_
    ext w
    simp [h v]
    ring
  have h1 := is_const_of_fderiv_eq_zero (fun v => (hd v).differentiableAt)
    (fun v => (hd v).fderiv) v 0
  simp only [inner_zero_right, norm_zero] at h1
  linarith

/-- If the exponential of a quadratic function is integrable, then the coefficient of the square is
negative. -/
private lemma coeff_neg_of_integrable {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f)
    {K c : ℝ} (hK : 0 < K) {q : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ v, f v = K * Real.exp (⟪q, v⟫_ℝ + c * ‖v‖ ^ 2)) : c < 0 := by
  by_contra! hc
  have hs : Integrable fun v => f v + f (-v) := hf.add hf.comp_neg
  have hle (v : EuclideanSpace ℝ (Fin 3)) : 2 * K ≤ f v + f (-v) := by
    rw [h, h, inner_neg_right, norm_neg]
    have h1 := Real.add_one_le_exp (⟪q, v⟫_ℝ + c * ‖v‖ ^ 2)
    have h2 := Real.add_one_le_exp (-⟪q, v⟫_ℝ + c * ‖v‖ ^ 2)
    have h3 : 0 ≤ c * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hcon : Integrable fun _ : EuclideanSpace ℝ (Fin 3) => 2 * K := by
    refine hs.mono' aestronglyMeasurable_const (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle v
  rw [integrable_const_iff] at hcon
  rcases hcon with h0 | h0
  · linarith
  · exact (measure_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) _).ne
      (measure_univ_of_isAddLeftInvariant _)

/-!

## C. Maxwellian distribution functions

-/

/-- The exponential of the quadratic function `m p ⬝ v + (m c / 2) |v|²` with `c < 0` is a
Maxwellian with the temperature `-1 / c`, in units of energy, and the mean velocity `-p / c`. The
temperature and the mean velocity do not depend on the mass. -/
private lemma exists_eq_maxwellian (s : ChargedParticle) (kB : BoltzmannConstant)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {K c : ℝ} (hK : 0 < K) (hc : c < 0) (hW : 0 < -1 / c)
    (p : EuclideanSpace ℝ (Fin 3))
    (hf : ∀ v, f v = K * Real.exp (⟪s.mass • p, v⟫_ℝ + s.mass * c / 2 * ‖v‖ ^ 2)) :
    ∃ n : ℝ, 0 < n ∧
      f = maxwellian s.mass kB (Temperature.ofEnergy kB (-1 / c) hW.le) n ((-1 / c) • p) := by
  set T := Temperature.ofEnergy kB (-1 / c) hW.le with hT
  set u := (-1 / c) • p with hu
  have hvt := thermalSpeed_pos s.mass_pos kB T (Temperature.ofEnergy_pos kB hW)
  have hm := s.mass_pos
  have hvt2 : thermalSpeed s.mass kB T ^ 2 = 2 * (-1 / c) / s.mass := by
    rw [hT, thermalSpeed_ofEnergy_sq s.mass_pos]
  refine ⟨K * Real.exp (‖u‖ ^ 2 / thermalSpeed s.mass kB T ^ 2) *
    (√Real.pi * thermalSpeed s.mass kB T) ^ 3, by positivity, ?_⟩
  funext v
  have h3 : (√Real.pi * thermalSpeed s.mass kB T) ^ 3 ≠ 0 := by positivity
  rw [maxwellian, mul_div_cancel_right₀ _ h3, hf v, mul_assoc, ← Real.exp_add]
  congr 2
  have h4 : p = (-c) • u := by
    rw [hu, smul_smul, neg_mul, mul_div_cancel₀ _ hc.ne, neg_neg, one_smul]
  rw [norm_sub_sq_real, hvt2, h4, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm u v]
  have hc0 := hc.ne
  field_simp
  ring

/-- Let the species of a plasma be the vertices of a connected graph. If collisions of each species
with itself and with its neighbours in the graph produce no entropy, then all distribution functions
are Maxwellians with a common temperature and a common mean velocity. -/
lemma exists_maxwellian_of_entropyProduction_eq_zero {ι : Type*} {G : SimpleGraph ι}
    (hG : G.Connected) (s : ι → ChargedParticle) (kB : BoltzmannConstant)
    {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ} (hpos : ∀ a v, 0 < f a v)
    (hf : ∀ a, ContDiff ℝ 1 (f a)) (hfi : ∀ a, Integrable (f a))
    (hint : ∀ a b, (a = b ∨ G.Adj a b) →
      Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        f a p.1 * f b p.2 * ⟪collisionDifference (s a) (s b) (fun v => Real.log (f a v))
          (fun v => Real.log (f b v)) p.1 p.2, landauTensor (p.1 - p.2) (collisionDifference (s a)
            (s b) (fun v => Real.log (f a v)) (fun v => Real.log (f b v)) p.1 p.2)⟫_ℝ)
    {κ : ι → ι → ℝ} (hκ : ∀ a b, (a = b ∨ G.Adj a b) → κ a b ≠ 0)
    (h0 : ∀ a b, (a = b ∨ G.Adj a b) → entropyProduction (s a) (s b) (κ a b) (f a) (f b) = 0) :
    ∃ (T : Temperature) (u : EuclideanSpace ℝ (Fin 3)), 0 < (T : ℝ) ∧
      ∀ a, ∃ n : ℝ, 0 < n ∧ f a = maxwellian (s a).mass kB T n u := by
  have hlog (a : ι) : ContDiff ℝ 1 fun v => Real.log (f a v) :=
    (hf a).log fun v => (hpos a v).ne'
  set g : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun a v => (1 / (s a).mass) • gradient (fun v => Real.log (f a v)) v with hg
  have hgc (a : ι) : Continuous (g a) := by
    have h := (hlog a).continuous_gradient one_ne_zero
    simp only [hg]
    fun_prop
  have hpar (a b : ι) (hab : a = b ∨ G.Adj a b) (v w : EuclideanSpace ℝ (Fin 3)) (hvw : v ≠ w) :
      ∃ k : ℝ, g a v - g b w = k • (v - w) :=
    exists_smul_of_integral_eq_zero
      (w := fun p => f a p.1 * f b p.2) (D := fun p => g a p.1 - g b p.2)
      (((hf a).continuous.comp continuous_fst).mul ((hf b).continuous.comp continuous_snd))
      (fun p => mul_pos (hpos _ _) (hpos _ _))
      (((hgc a).comp continuous_fst).sub ((hgc b).comp continuous_snd)) (hint a b hab)
      ((mul_eq_zero.mp (h0 a b hab)).resolve_left (hκ a b hab)) hvw
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨p, c, hpc⟩ := exists_eq_add_smul_of_parallel_increments_family hrank hG
    (fun a v w => hpar a a (Or.inl rfl) v w) fun a b hab v w => hpar a b (Or.inr hab) v w
  have hgrad (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : gradient (fun v => Real.log (f a v)) v =
      (s a).mass • p + ((s a).mass * c) • v := by
    have h1 := congrArg (fun x => (s a).mass • x) (hpc a v)
    simp only [hg, smul_smul, smul_add, mul_one_div_cancel (s a).mass_ne_zero, one_smul] at h1
    exact h1
  have hexp (a : ι) (v : EuclideanSpace ℝ (Fin 3)) : f a v = f a 0 *
      Real.exp (⟪(s a).mass • p, v⟫_ℝ + (s a).mass * c / 2 * ‖v‖ ^ 2) := by
    have h1 := eq_quadratic_of_gradient ((hlog a).differentiable one_ne_zero) (hgrad a) v
    rw [← Real.exp_log (hpos a v), h1, add_assoc, Real.exp_add, Real.exp_log (hpos a 0)]
  obtain ⟨a₀⟩ := hG.nonempty
  have hc : c < 0 := by
    have h1 := coeff_neg_of_integrable (hfi a₀) (hpos a₀ 0) (hexp a₀)
    have h2 := (s a₀).mass_pos
    by_contra! h3
    have : 0 ≤ (s a₀).mass * c / 2 := by positivity
    linarith
  have hW : 0 < -1 / c := div_pos_of_neg_of_neg (by norm_num) hc
  exact ⟨Temperature.ofEnergy kB (-1 / c) hW.le, (-1 / c) • p, Temperature.ofEnergy_pos kB hW,
    fun a => exists_eq_maxwellian (s a) kB (hpos a 0) hc hW p (hexp a)⟩

/-- If collisions of a species with itself produce no entropy, then the distribution function is a
Maxwellian. -/
lemma eq_maxwellian_of_entropyProduction_eq_zero (s : ChargedParticle) (kB : BoltzmannConstant)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hpos : ∀ v, 0 < f v) (hf : ContDiff ℝ 1 f)
    (hfi : Integrable f)
    (hint : Integrable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      f p.1 * f p.2 * ⟪collisionDifference s s (fun v => Real.log (f v)) (fun v => Real.log (f v))
        p.1 p.2, landauTensor (p.1 - p.2) (collisionDifference s s (fun v => Real.log (f v))
          (fun v => Real.log (f v)) p.1 p.2)⟫_ℝ)
    {κ : ℝ} (hκ : κ ≠ 0) (h0 : entropyProduction s s κ f f = 0) :
    ∃ (T : Temperature) (u : EuclideanSpace ℝ (Fin 3)) (n : ℝ), 0 < (T : ℝ) ∧ 0 < n ∧
      f = maxwellian s.mass kB T n u := by
  obtain ⟨T, u, hT, h⟩ := exists_maxwellian_of_entropyProduction_eq_zero
    (G := (⊥ : SimpleGraph Unit)) (SimpleGraph.connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩)
      (fun _ => s) kB
    (f := fun _ => f) (fun _ => hpos) (fun _ => hf) (fun _ => hfi) (fun _ _ _ => hint)
    (κ := fun _ _ => κ) (fun _ _ _ => hκ) (fun _ _ _ => h0)
  obtain ⟨n, hn, hfn⟩ := h ()
  exact ⟨T, u, n, hT, hn, hfn⟩

/-- Two species with Maxwellian distribution functions at a common temperature and mean velocity
produce no entropy. -/
lemma entropyProduction_maxwellian (a b : ChargedParticle) (κ : ℝ) (kB : BoltzmannConstant)
    {T : Temperature} (hT : 0 < (T : ℝ)) {n n' : ℝ} (hn : 0 < n) (hn' : 0 < n')
    (u : EuclideanSpace ℝ (Fin 3)) :
    entropyProduction a b κ (maxwellian a.mass kB T n u) (maxwellian b.mass kB T n' u) = 0 := by
  have h (v v' : EuclideanSpace ℝ (Fin 3)) :
      collisionDifference a b (fun v => Real.log (maxwellian a.mass kB T n u v))
        (fun v => Real.log (maxwellian b.mass kB T n' u v)) v v' =
          (-(1 / (kB * (T : ℝ)))) • (v - v') := by
    rw [collisionDifference, a.gradient_log_maxwellian kB hT hn,
      b.gradient_log_maxwellian kB hT hn', smul_smul, smul_smul]
    have h1 (s : ChargedParticle) : 1 / s.mass * -(s.mass / (kB * T)) = -(1 / (kB * T)) := by
      have := s.mass_ne_zero
      have := hT.ne'
      have := kB.val_pos.ne'
      field_simp
    rw [h1, h1, ← smul_sub, sub_sub_sub_cancel_right]
  simp only [entropyProduction, h, map_smul, landauTensor_apply_self, smul_zero, inner_zero_right,
    mul_zero, integral_zero]

end Plasma
