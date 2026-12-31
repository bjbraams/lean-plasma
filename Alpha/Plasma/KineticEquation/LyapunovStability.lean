/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.KineticEquation.EnergyCasimir
public import Alpha.Plasma.KineticEquation.PeriodicEnergy
import Alpha.KineticTheory.KineticEquation.Casimir
/-!

# Nonlinear stability of distributions that decrease with the energy

A uniform plasma with decreasing energy distributions is stable.

## i. Overview

A uniform plasma without electric and magnetic fields, in which the distribution function of each
species is a decreasing function of the kinetic energy `ε = m |v|² / 2`, is in equilibrium. This
file proves that it is stable for perturbations of any size in a periodic cell, by the
energy–Casimir method.

The equilibrium distribution of a species is `f₀ = G(ε)` for energies below `e₀` and zero above it.
It has a kink at the energy `e₀` and is only Lipschitz continuous, so that it is not itself one of
the differentiable solutions considered here. Such solutions can be arbitrarily close to it. The
slope of `G` is between `-K` and `-k` with `0 < k ≤ K`. The energy plus the integral of a function
`c(f)` with `c'(G(ε)) = -ε` is conserved, and its difference from the value at the equilibrium is at
least

`∑ ∫∫ ((f - f₀)² / (2 K) + max (ε - e₀) 0 f) dv dx + ∫ (ε₀ |E|² / 2 + |B|² / (2 μ₀)) dx`

and at most the same expression with `k` in place of `K`. This expression measures the deviation
from the equilibrium. It contains the integral of the square of `f - f₀`, the energy above `e₀` of
the particles outside the support of `f₀`, and the energy of the fields. At all times it is bounded
by a constant times its value at the initial time. The constant is the largest ratio `K / k`.

The results are stated for the Vlasov–Maxwell system and for the Vlasov–Poisson system with a
uniform background of charge. They are estimates for given solutions that are continuously
differentiable, not negative, periodic in space, and zero at every time above some speed. The
existence of such solutions is not proved here. The condition on the slope of `G` excludes a
Maxwellian distribution, for which the slope tends to zero at large energies. Only the values of `G`
for energies between zero and `e₀` enter in the equilibrium. If the particles and the background are
not neutral in the equilibrium, the estimates remain true, but the deviation cannot be small.

## ii. Key results

- `Plasma.IsEnergyProfile` : The assumptions on the distribution as a function of the energy.
- `Plasma.IsEnergyProfile.casimir_bounds` : The bounds on the energy plus the Casimir function.
- `Plasma.equilibriumDeviation` : The deviation from the equilibrium.
- `Plasma.IsVlasovMaxwellSolution.equilibriumDeviation_le`,
  `Plasma.IsPeriodicVlasovPoissonSolution.equilibriumDeviation_le` : Stability of the equilibrium.

## iii. Table of contents

- A. Distributions as functions of the energy
- B. The bounds on the energy plus the Casimir function
- C. The deviation from the equilibrium
- D. Integrals over the cell and the velocities
- E. Stability

## iv. References

* D. D. Holm, J. E. Marsden, T. Ratiu and A. Weinstein, Nonlinear stability of fluid and plasma
  equilibria, Physics Reports 123, 1 (1985). [ref: holm_marsden_ratiu_weinstein_1985]
-/

@[expose] public section

namespace Plasma

open KineticTheory

open Electromagnetism.ThreeDimension

open TimeAndSpace

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism MeasureTheory KineticTheory.VelocityDistribution
    Set

/-!

## A. Distributions as functions of the energy

-/

/-- The function `G` of the energy is zero at `e₀`, and its slope is between `-K` and `-k`, where
`k` is positive. -/
structure IsEnergyProfile (G : ℝ → ℝ) (e₀ k K : ℝ) : Prop where
  /-- The lower bound `k` of the slope is positive. -/
  pos : 0 < k
  /-- The function is zero at `e₀`. -/
  eq_zero : G e₀ = 0
  /-- The function decreases at least with the slope `k`. -/
  le_sub : ∀ e e', e ≤ e' → k * (e' - e) ≤ G e - G e'
  /-- The function decreases at most with the slope `K`. -/
  sub_le : ∀ e e', e ≤ e' → G e - G e' ≤ K * (e' - e)

/-- A linear function of the energy with the slope `-k` satisfies the assumptions. -/
lemma isEnergyProfile_linear {k : ℝ} (hk : 0 < k) (e₀ : ℝ) :
    IsEnergyProfile (fun e => k * (e₀ - e)) e₀ k k :=
  ⟨hk, by simp, fun e e' _ => by linarith, fun e e' _ => by linarith⟩

namespace IsEnergyProfile

variable {G : ℝ → ℝ} {e₀ k K : ℝ}

/-- The bounds on the slope are ordered. -/
lemma le (h : IsEnergyProfile G e₀ k K) : k ≤ K := by
  have h1 := h.le_sub 0 1 zero_le_one
  have h2 := h.sub_le 0 1 zero_le_one
  linarith

/-- The larger bound on the slope is positive. -/
lemma pos' (h : IsEnergyProfile G e₀ k K) : 0 < K := h.pos.trans_le h.le

/-- The distribution is a strictly decreasing function of the energy. -/
lemma strictAnti (h : IsEnergyProfile G e₀ k K) : StrictAnti G := fun e e' he => by
  have h1 := h.le_sub e e' he.le
  have h2 := mul_pos h.pos (sub_pos.mpr he)
  linarith

/-- The distribution is a continuous function of the energy. -/
lemma continuous (h : IsEnergyProfile G e₀ k K) : Continuous G := by
  refine (LipschitzWith.of_dist_le' (K := K) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.strictAnti.antitone hxy)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.sub_le x y hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h.strictAnti.antitone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.sub_le y x hxy

/-- Every value of the distribution is taken at some energy. -/
lemma surjective (h : IsEnergyProfile G e₀ k K) : Function.Surjective G := fun y => by
  have hk := h.pos
  have h0 : 0 ≤ |y| / k := by positivity
  have hc : k * (|y| / k) = |y| := by field_simp
  have h1 := h.le_sub e₀ (e₀ + |y| / k) (by linarith)
  have h2 := h.le_sub (e₀ - |y| / k) e₀ (by linarith)
  rw [h.eq_zero, add_sub_cancel_left, hc] at h1
  rw [h.eq_zero, sub_sub_cancel, hc] at h2
  exact mem_range_of_exists_le_of_exists_ge h.continuous
    ⟨e₀ + |y| / k, by linarith [neg_abs_le y]⟩ ⟨e₀ - |y| / k, by linarith [le_abs_self y]⟩

/-- The energy as a function of the value of the distribution. -/
lemma apply_invFun (h : IsEnergyProfile G e₀ k K) (y : ℝ) : G (Function.invFun G y) = y :=
  Function.rightInverse_invFun h.surjective y

/-- The energy at which the distribution has the value `G e`. -/
lemma invFun_apply (h : IsEnergyProfile G e₀ k K) (e : ℝ) : Function.invFun G (G e) = e :=
  Function.leftInverse_invFun h.strictAnti.injective e

/-- The slope of the inverse function is between `-1 / k` and `-1 / K`. -/
lemma invFun_bounds (h : IsEnergyProfile G e₀ k K) {u w : ℝ} (huw : u ≤ w) :
    (w - u) / K ≤ Function.invFun G u - Function.invFun G w ∧
      Function.invFun G u - Function.invFun G w ≤ (w - u) / k := by
  have hle : Function.invFun G w ≤ Function.invFun G u := by
    rw [← h.strictAnti.le_iff_ge, h.apply_invFun, h.apply_invFun]
    exact huw
  have h1 := h.le_sub _ _ hle
  have h2 := h.sub_le _ _ hle
  rw [h.apply_invFun, h.apply_invFun] at h1 h2
  rw [div_le_iff₀ h.pos', le_div_iff₀ h.pos]
  constructor <;> linarith

/-- The inverse function is continuous. -/
lemma continuous_invFun (h : IsEnergyProfile G e₀ k K) : Continuous (Function.invFun G) := by
  have hk := h.pos
  have hK := h.pos'
  refine (LipschitzWith.of_dist_le' (K := k⁻¹) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · obtain ⟨h1, h2⟩ := h.invFun_bounds hxy
    have h0 : 0 ≤ (y - x) / K := div_nonneg (sub_nonneg.mpr hxy) hK.le
    rw [abs_of_nonneg (h0.trans h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy),
      ← div_eq_inv_mul]
    exact h2
  · obtain ⟨h1, h2⟩ := h.invFun_bounds hxy
    have h0 : 0 ≤ (x - y) / K := div_nonneg (sub_nonneg.mpr hxy) hK.le
    rw [abs_sub_comm, abs_of_nonneg (h0.trans h1), abs_of_nonneg (sub_nonneg.mpr hxy),
      ← div_eq_inv_mul]
    exact h2

/-!

## B. The bounds on the energy plus the Casimir function

-/

/-- The derivative of the density of the Casimir integral is the negative of the energy. -/
lemma hasDerivAt_casimir (h : IsEnergyProfile G e₀ k K) (y : ℝ) :
    HasDerivAt (casimirDensity G) (-Function.invFun G y) y :=
  (h.continuous_invFun.integral_hasStrictDerivAt (G 0) y).hasDerivAt.fun_neg

/-- The density of the Casimir integral is continuously differentiable. -/
lemma contDiff_casimir (h : IsEnergyProfile G e₀ k K) : ContDiff ℝ 1 (casimirDensity G) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (h.hasDerivAt_casimir y).differentiableAt, ?_⟩
  rw [funext fun y => (h.hasDerivAt_casimir y).deriv]
  exact h.continuous_invFun.neg

/-- A function that is zero at `g`, decreases to the left of `g` and increases to the right of `g`
is not negative. -/
private lemma nonneg_of_deriv_mul_nonneg {ψ ψ' : ℝ → ℝ} (hd : ∀ y, HasDerivAt ψ (ψ' y) y) {g : ℝ}
    (hg : ψ g = 0) (h : ∀ y, 0 ≤ ψ' y * (y - g)) (y : ℝ) : 0 ≤ ψ y := by
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  rcases lt_trichotomy y g with hy | rfl | hy
  · obtain ⟨ξ, hξ, h1⟩ := exists_hasDerivAt_eq_slope ψ ψ' hy hc.continuousOn fun x _ => hd x
    have h2 : ψ' ξ ≤ 0 := by
      by_contra hcon
      have := mul_neg_of_pos_of_neg (not_le.mp hcon) (sub_neg.mpr hξ.2)
      linarith [h ξ]
    rw [h1, hg, div_le_iff₀ (sub_pos.mpr hy)] at h2
    linarith
  · exact hg.ge
  · obtain ⟨ξ, hξ, h1⟩ := exists_hasDerivAt_eq_slope ψ ψ' hy hc.continuousOn fun x _ => hd x
    have h2 : 0 ≤ ψ' ξ := by
      by_contra hcon
      have := mul_neg_of_neg_of_pos (not_le.mp hcon) (sub_pos.mpr hξ.1)
      linarith [h ξ]
    rw [h1, hg, le_div_iff₀ (sub_pos.mpr hy)] at h2
    linarith

/-- The difference between the Casimir function and its tangent at `g` is between
`(y - g)² / (2 K)` and `(y - g)² / (2 k)`. -/
lemma casimir_sub_tangent_bounds (h : IsEnergyProfile G e₀ k K) (g y : ℝ) :
    (y - g) ^ 2 / (2 * K) ≤
        casimirDensity G y - casimirDensity G g + Function.invFun G g * (y - g) ∧
      casimirDensity G y - casimirDensity G g + Function.invFun G g * (y - g) ≤
        (y - g) ^ 2 / (2 * k) := by
  have hk := h.pos
  have hK := h.pos'
  have hq (κ y : ℝ) (hκ : 0 < κ) :
      HasDerivAt (fun y => (y - g) ^ 2 / (2 * κ)) ((y - g) / κ) y := by
    refine ((((hasDerivAt_id y).sub_const g).fun_pow 2).div_const (2 * κ)).congr_deriv ?_
    simp only [id]
    field_simp
    norm_num [mul_comm]
  have hD (y : ℝ) : HasDerivAt
      (fun y => casimirDensity G y - casimirDensity G g + Function.invFun G g * (y - g))
      (Function.invFun G g - Function.invFun G y) y := by
    refine (((h.hasDerivAt_casimir y).sub_const _).add
      (((hasDerivAt_id y).sub_const g).const_mul _)).congr_deriv ?_
    ring
  have hb (y : ℝ) : (y - g) / K * (y - g) ≤
      (Function.invFun G g - Function.invFun G y) * (y - g) ∧
        (Function.invFun G g - Function.invFun G y) * (y - g) ≤ (y - g) / k * (y - g) := by
    rcases le_total g y with hy | hy
    · obtain ⟨h1, h2⟩ := h.invFun_bounds hy
      exact ⟨mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hy),
        mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy)⟩
    · obtain ⟨h1, h2⟩ := h.invFun_bounds hy
      have e1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hy)
      have e2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy)
      constructor
      · calc (y - g) / K * (y - g) = (g - y) / K * (g - y) := by ring
          _ ≤ _ := e1
          _ = _ := by ring
      · calc (Function.invFun G g - Function.invFun G y) * (y - g) =
              (Function.invFun G y - Function.invFun G g) * (g - y) := by ring
          _ ≤ _ := e2
          _ = _ := by ring
  constructor
  · have := nonneg_of_deriv_mul_nonneg (fun y => (hD y).fun_sub (hq K y hK)) (g := g) (by simp)
      (fun y => by rw [sub_mul]; linarith [(hb y).1]) y
    linarith
  · have := nonneg_of_deriv_mul_nonneg (fun y => (hq k y hk).fun_sub (hD y)) (g := g) (by simp)
      (fun y => by rw [sub_mul]; linarith [(hb y).2]) y
    linarith

/-- The bounds on the sum of the energy and the Casimir function. The distribution function has the
value `y`, and the equilibrium has the value `max (G e) 0` at the energy `e`. -/
lemma casimir_bounds (h : IsEnergyProfile G e₀ k K) (e y : ℝ) :
    (y - max (G e) 0) ^ 2 / (2 * K) + max (e - e₀) 0 * y ≤
        e * y + casimirDensity G y - (e * max (G e) 0 + casimirDensity G (max (G e) 0)) ∧
      e * y + casimirDensity G y - (e * max (G e) 0 + casimirDensity G (max (G e) 0)) ≤
        (y - max (G e) 0) ^ 2 / (2 * k) + max (e - e₀) 0 * y := by
  obtain ⟨h1, h2⟩ := h.casimir_sub_tangent_bounds (max (G e) 0) y
  rcases le_total e e₀ with he | he
  · have hG : 0 ≤ G e := h.eq_zero ▸ h.strictAnti.antitone he
    rw [max_eq_left hG, h.invFun_apply] at h1 h2
    rw [max_eq_left hG, max_eq_right (sub_nonpos.mpr he)]
    constructor <;> linarith
  · have hG : G e ≤ 0 := h.eq_zero ▸ h.strictAnti.antitone he
    have h0 : Function.invFun G 0 = e₀ := by rw [← h.eq_zero, h.invFun_apply]
    rw [max_eq_right hG, h0] at h1 h2
    rw [max_eq_right hG, max_eq_left (sub_nonneg.mpr he)]
    constructor <;> linarith

end IsEnergyProfile

/-!

## C. The deviation from the equilibrium

-/

/-- The equilibrium distribution of the velocities. It is `G` of the kinetic energy where this is
positive, and zero elsewhere. -/
noncomputable def energyDistribution (s : ChargedParticle) (G : ℝ → ℝ) : VelocityDistribution :=
  fun v => max (G (s.kineticEnergy v)) 0

/-- The deviation of the distribution function `g` of one species from the equilibrium. The integral
extends over a cell with the sides `L j` and all velocities. The integrand contains the square of
the difference with the weight `1 / (2 κ)`, and the energy above `e₀` of the particles. -/
noncomputable def distributionDeviation (s : ChargedParticle) (G : ℝ → ℝ) (e₀ κ : ℝ) (L : Fin 3 → ℝ)
    (g : Space → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ y in Icc 0 L, ∫ v, ((g (pointOfCoord y) v - energyDistribution s G v) ^ 2 / (2 * κ) +
    max (s.kineticEnergy v - e₀) 0 * g (pointOfCoord y) v)

variable {ι : Type} [Fintype ι] {𝓕 : FreeSpace} {s : ι → ChargedParticle}
  {f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} {E : ElectricField} {B : MagneticField}
  {R : Time → ℝ} {L : Fin 3 → ℝ} {G : ι → ℝ → ℝ} {e₀ k K : ι → ℝ}

/-- The deviation of the plasma from the equilibrium without fields. It is the sum of the deviations
of the distribution functions and the energy of the fields in the cell. -/
noncomputable def equilibriumDeviation (𝓕 : FreeSpace) (s : ι → ChargedParticle) (G : ι → ℝ → ℝ)
    (e₀ κ : ι → ℝ) (L : Fin 3 → ℝ) (f : ι → Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ)
    (E : ElectricField) (B : MagneticField) (t : Time) : ℝ :=
  (∑ i, distributionDeviation (s i) (G i) (e₀ i) (κ i) L (f i t)) +
    ∫ y in Icc 0 L, fieldEnergyDensity 𝓕 E B t (pointOfCoord y)

/-!

## D. Integrals over the cell and the velocities

-/

/-- The integral over the velocities of a continuous function that is zero above a fixed speed
exists and is integrable over the cell. -/
private lemma integrable_cell {R : ℝ} {Φ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : Continuous ↿Φ) (h0 : ∀ y v, R < ‖v‖ → Φ y v = 0) (L : Fin 3 → ℝ) :
    (∀ y, Integrable (Φ y)) ∧ IntegrableOn (fun y => ∫ v, Φ y v) (Icc 0 L) := by
  have hz (y : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∉ Metric.closedBall 0 R) :
      Φ y v = 0 := h0 y v (by simpa using hv)
  refine ⟨fun y => (hΦ.comp (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
    (y, v))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 R) (hz y)), ?_⟩
  have h1 : Continuous fun y => ∫ v in Metric.closedBall 0 R, Φ y v :=
    continuous_parametric_integral_of_continuous hΦ (isCompact_closedBall 0 R)
  simp only [fun y => setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (hz y)] at h1
  exact h1.continuousOn.integrableOn_compact isCompact_Icc

/-- The kinetic energy is a continuous function of the velocity. -/
private lemma continuous_kineticEnergy (s : ChargedParticle) : Continuous s.kineticEnergy :=
  continuous_const.mul (continuous_norm.pow 2)

/-- The equilibrium distribution is zero above a certain speed. -/
private lemma energyDistribution_eq_zero (s : ChargedParticle) {G : ℝ → ℝ} {e₀ k K : ℝ}
    (hG : IsEnergyProfile G e₀ k K) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 1 + 2 * |e₀| / s.mass < ‖v‖) : energyDistribution s G v = 0 ∧ e₀ ≤ s.kineticEnergy v := by
  have hm := s.mass_pos
  have h0 : 0 ≤ 2 * |e₀| / s.mass := by positivity
  have h1 : 2 * |e₀| / s.mass ≤ ‖v‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ hm] at h1
  have h2 : e₀ ≤ s.kineticEnergy v := by
    rw [kineticEnergy]
    linarith [le_abs_self e₀]
  exact ⟨max_eq_right (hG.eq_zero ▸ hG.strictAnti.antitone h2), h2⟩

/-- The distribution function at a fixed time is a continuous function of the coordinates and the
velocity. -/
private lemma continuous_comp_pointOfCoord {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : HasBoundedVelocities f R) (t : Time) :
    Continuous fun q : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) => f t (pointOfCoord q.1) q.2 :=
  hf.contDiff.continuous.comp (continuous_const.prodMk
    (((contDiff_pointOfCoord (k := 0)).continuous.comp continuous_fst).prodMk continuous_snd))

/-- The integral over the cell and the velocities is linear. -/
private lemma integral_cell_add_sub {Φ₁ Φ₂ Φ₃ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {L : Fin 3 → ℝ}
    (h₁ : (∀ y, Integrable (Φ₁ y)) ∧ IntegrableOn (fun y => ∫ v, Φ₁ y v) (Icc 0 L))
    (h₂ : (∀ y, Integrable (Φ₂ y)) ∧ IntegrableOn (fun y => ∫ v, Φ₂ y v) (Icc 0 L))
    (h₃ : (∀ y, Integrable (Φ₃ y)) ∧ IntegrableOn (fun y => ∫ v, Φ₃ y v) (Icc 0 L)) :
    (∫ y in Icc 0 L, ∫ v, Φ₁ y v) + (∫ y in Icc 0 L, ∫ v, Φ₂ y v) -
        (∫ y in Icc 0 L, ∫ v, Φ₃ y v) =
      ∫ y in Icc 0 L, ∫ v, (Φ₁ y v + Φ₂ y v - Φ₃ y v) := by
  rw [← integral_add h₁.2 h₂.2, ← integral_sub (by exact h₁.2.add h₂.2) h₃.2]
  congr 1
  funext y
  rw [← integral_add (h₁.1 y) (h₂.1 y), ← integral_sub (by exact (h₁.1 y).add (h₂.1 y)) (h₃.1 y)]

/-- The integrals in the definition of the deviation exist. -/
private lemma integrable_deviation (s : ChargedParticle) {G : ℝ → ℝ} {e₀ k K : ℝ}
    (hG : IsEnergyProfile G e₀ k K) (L : Fin 3 → ℝ)
    {f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : HasBoundedVelocities f R) (t : Time)
    (κ : ℝ) :
    (∀ y, Integrable fun v =>
        (f t (pointOfCoord y) v - energyDistribution s G v) ^ 2 / (2 * κ) +
          max (s.kineticEnergy v - e₀) 0 * f t (pointOfCoord y) v) ∧
      IntegrableOn (fun y => ∫ v,
        ((f t (pointOfCoord y) v - energyDistribution s G v) ^ 2 / (2 * κ) +
          max (s.kineticEnergy v - e₀) 0 * f t (pointOfCoord y) v)) (Icc 0 L) := by
  have hε := continuous_kineticEnergy s
  have hf₀c : Continuous (energyDistribution s G) := (hG.continuous.comp hε).max continuous_const
  have hfc := continuous_comp_pointOfCoord hf t
  have hc : Continuous fun q : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      (f t (pointOfCoord q.1) q.2 - energyDistribution s G q.2) ^ 2 / (2 * κ) +
        max (s.kineticEnergy q.2 - e₀) 0 * f t (pointOfCoord q.1) q.2 := by
    have h1 := hε.comp (continuous_snd (X := Fin 3 → ℝ) (Y := EuclideanSpace ℝ (Fin 3)))
    have h2 := hf₀c.comp (continuous_snd (X := Fin 3 → ℝ) (Y := EuclideanSpace ℝ (Fin 3)))
    exact (((hfc.sub h2).pow 2).div_const (2 * κ)).add
      (((h1.sub continuous_const).max continuous_const).mul hfc)
  exact integrable_cell (R := max (R t) (1 + 2 * |e₀| / s.mass)) hc (fun y v hv => by
    simp only [hf.eq_zero t _ v ((le_max_left _ _).trans_lt hv),
      (energyDistribution_eq_zero s hG ((le_max_right _ _).trans_lt hv)).1]
    simp) L

/-- The kinetic energy plus the Casimir integral of one species in the cell, in excess of the value
at the equilibrium, is bounded by the deviations with the constants `K` and `k`. -/
private lemma distributionDeviation_bounds (s : ChargedParticle) {G : ℝ → ℝ} {e₀ k K : ℝ}
    (hG : IsEnergyProfile G e₀ k K) (L : Fin 3 → ℝ) : ∃ A : ℝ,
      ∀ f : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ, HasBoundedVelocities f R → ∀ t,
        distributionDeviation s G e₀ K L (f t) ≤
            (∫ y in Icc 0 L, kineticEnergyDensity (f t (pointOfCoord y)) s.mass) +
              (∫ y in Icc 0 L, ∫ v, (casimirDensity G (f t (pointOfCoord y) v) -
                casimirDensity G 0)) - A ∧
          (∫ y in Icc 0 L, kineticEnergyDensity (f t (pointOfCoord y)) s.mass) +
              (∫ y in Icc 0 L, ∫ v, (casimirDensity G (f t (pointOfCoord y) v) -
                casimirDensity G 0)) - A ≤ distributionDeviation s G e₀ k L (f t) := by
  set f₀ := energyDistribution s G with hf₀
  set c : ℝ → ℝ := fun y => casimirDensity G y - casimirDensity G 0 with hc
  have hcc : Continuous c := hG.contDiff_casimir.continuous.sub continuous_const
  have hc0 : c 0 = 0 := sub_self _
  have hε := continuous_kineticEnergy s
  have hf₀c : Continuous f₀ := (hG.continuous.comp hε).max continuous_const
  refine ⟨∫ y in Icc (0 : Fin 3 → ℝ) L, ∫ v, (s.kineticEnergy v * f₀ v + c (f₀ v)),
    fun f hf t => ?_⟩
  set R' := max (R t) (1 + 2 * |e₀| / s.mass) with hR'
  have hfz (y : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (hv : R' < ‖v‖) :
      f t (pointOfCoord y) v = 0 := hf.eq_zero t _ v ((le_max_left _ _).trans_lt hv)
  have hf₀z (v : EuclideanSpace ℝ (Fin 3)) (hv : R' < ‖v‖) : f₀ v = 0 :=
    (energyDistribution_eq_zero s hG ((le_max_right _ _).trans_lt hv)).1
  have hfc := continuous_comp_pointOfCoord hf t
  have hεc := hε.comp (continuous_snd (X := Fin 3 → ℝ) (Y := EuclideanSpace ℝ (Fin 3)))
  have hf₀c' := hf₀c.comp (continuous_snd (X := Fin 3 → ℝ) (Y := EuclideanSpace ℝ (Fin 3)))
  have i1 := integrable_cell (R := R')
    (Φ := fun y v => s.kineticEnergy v * f t (pointOfCoord y) v) (hεc.mul hfc)
    (fun y v hv => by simp only [hfz y v hv, mul_zero]) L
  have i2 := integrable_cell (R := R') (Φ := fun y v => c (f t (pointOfCoord y) v))
    (hcc.comp hfc) (fun y v hv => by simp only [hfz y v hv, hc0]) L
  have i3 := integrable_cell (R := R')
    (Φ := fun _ v => s.kineticEnergy v * f₀ v + c (f₀ v))
    ((hεc.mul hf₀c').add (hcc.comp hf₀c'))
    (fun y v hv => by simp only [hf₀z v hv, hc0, mul_zero, add_zero]) L
  have hdev := integrable_deviation s hG L hf t
  have hsum : (∫ y in Icc 0 L, kineticEnergyDensity (f t (pointOfCoord y)) s.mass) +
      (∫ y in Icc 0 L, ∫ v, c (f t (pointOfCoord y) v)) -
        (∫ y in Icc (0 : Fin 3 → ℝ) L, ∫ v, (s.kineticEnergy v * f₀ v + c (f₀ v))) =
      ∫ y in Icc 0 L, ∫ v, (s.kineticEnergy v * f t (pointOfCoord y) v +
        c (f t (pointOfCoord y) v) - (s.kineticEnergy v * f₀ v + c (f₀ v))) :=
    integral_cell_add_sub i1 i2 i3
  have hdiff := integrable_cell (R := R')
    (Φ := fun y v => s.kineticEnergy v * f t (pointOfCoord y) v +
        c (f t (pointOfCoord y) v) - (s.kineticEnergy v * f₀ v + c (f₀ v)))
    (((hεc.mul hfc).add (hcc.comp hfc)).sub ((hεc.mul hf₀c').add (hcc.comp hf₀c')))
    (fun y v hv => by simp only [hfz y v hv, hf₀z v hv]; simp) L
  rw [hsum]
  constructor
  · refine setIntegral_mono (hdev K).2 hdiff.2 fun y =>
      integral_mono ((hdev K).1 y) (hdiff.1 y) fun v => ?_
    have := (hG.casimir_bounds (s.kineticEnergy v) (f t (pointOfCoord y) v)).1
    simp only [hc, hf₀, energyDistribution]
    linarith
  · refine setIntegral_mono hdiff.2 (hdev k).2 fun y =>
      integral_mono (hdiff.1 y) ((hdev k).1 y) fun v => ?_
    have := (hG.casimir_bounds (s.kineticEnergy v) (f t (pointOfCoord y) v)).2
    simp only [hc, hf₀, energyDistribution]
    linarith

/-!

## E. Stability

-/

/-- The stability estimate for solutions of the Vlasov equations that conserve the energy in the
cell. -/
private lemma equilibriumDeviation_le_of_cellEnergy
    (h : ∀ i, (s i).IsVlasovSolution E B (f i))
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hG : ∀ i, IsEnergyProfile (G i) (e₀ i) (k i) (K i))
    (hL : 0 ≤ L) (hfp : ∀ i t, IsBoxPeriodic 0 L (f i t))
    (hW : ∀ t t', cellEnergy 𝓕 s f E B L t = cellEnergy 𝓕 s f E B L t') (t t' : Time) :
    equilibriumDeviation 𝓕 s G e₀ K L f E B t ≤ equilibriumDeviation 𝓕 s G e₀ k L f E B t' := by
  choose A hA using fun i => distributionDeviation_bounds (R := R) (s i) (hG i) L
  have hC (i : ι) : ∫ y in Icc 0 L, ∫ v, (casimirDensity (G i) (f i t (pointOfCoord y) v) -
      casimirDensity (G i) 0) = ∫ y in Icc 0 L, ∫ v,
        (casimirDensity (G i) (f i t' (pointOfCoord y) v) - casimirDensity (G i) 0) :=
    (h i).casimir_of_periodic (hf i) (G := fun y => casimirDensity (G i) y - casimirDensity (G i) 0)
      ((hG i).contDiff_casimir.sub contDiff_const) (sub_self _) hL
      (fun t x v j => congrFun (hfp i t j x) v) t t'
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hA i (f i) (hf i) t).1
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hA i (f i) (hf i) t').2
  have hE := hW t t'
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hC] at h1 h2
  simp only [cellEnergy] at hE
  simp only [equilibriumDeviation]
  linarith

/-- **Stability of the uniform equilibrium for the Vlasov–Maxwell system.** The deviation with the
larger constants `K` at the time `t` is not larger than the deviation with the smaller constants `k`
at any other time `t'`. -/
lemma IsVlasovMaxwellSolution.equilibriumDeviation_le (h : IsVlasovMaxwellSolution 𝓕 s f E B)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hE : ContDiff ℝ 1 ↿E) (hB : ContDiff ℝ 1 ↿B)
    (hL : 0 ≤ L) (hfp : ∀ i t, IsBoxPeriodic 0 L (f i t)) (hEp : ∀ t, IsBoxPeriodic 0 L (E t))
    (hBp : ∀ t, IsBoxPeriodic 0 L (B t)) (hG : ∀ i, IsEnergyProfile (G i) (e₀ i) (k i) (K i))
    (t t' : Time) :
    equilibriumDeviation 𝓕 s G e₀ K L f E B t ≤ equilibriumDeviation 𝓕 s G e₀ k L f E B t' :=
  equilibriumDeviation_le_of_cellEnergy h.vlasov hf hG hL hfp
    (h.cellEnergy_eq hf hE hB hL hfp hEp hBp) t t'

/-- **Stability of the uniform equilibrium for the Vlasov–Poisson system.** The deviation with the
larger constants `K` at the time `t` is not larger than the deviation with the smaller constants `k`
at any other time `t'`. -/
lemma IsPeriodicVlasovPoissonSolution.equilibriumDeviation_le {ρ₀ : ℝ} {φ : Time → Space → ℝ}
    (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ) (hf : ∀ i, HasBoundedVelocities (f i) R)
    (hφ : ContDiff ℝ 3 ↿φ) (hL : 0 ≤ L) (hG : ∀ i, IsEnergyProfile (G i) (e₀ i) (k i) (K i))
    (t t' : Time) : equilibriumDeviation 𝓕 s G e₀ K L f (electrostaticField φ) 0 t ≤
      equilibriumDeviation 𝓕 s G e₀ k L f (electrostaticField φ) 0 t' :=
  equilibriumDeviation_le_of_cellEnergy h.vlasov hf hG hL
    (fun i t j x => by
      funext v
      simpa using h.periodic_distribution i t x v j) (h.cellEnergy_eq hf hφ hL) t t'

/-- The deviations with the constants `k` and `K` are equivalent for distribution functions that are
not negative. The constant `C` is a bound for the ratios `K / k`. -/
lemma equilibriumDeviation_le_mul (hf : ∀ i, HasBoundedVelocities (f i) R)
    (hG : ∀ i, IsEnergyProfile (G i) (e₀ i) (k i) (K i)) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ i, K i ≤ C * k i) (t : Time) (hpos : ∀ i x v, 0 ≤ f i t x v) :
    equilibriumDeviation 𝓕 s G e₀ k L f E B t ≤
      C * equilibriumDeviation 𝓕 s G e₀ K L f E B t := by
  have hW : 0 ≤ ∫ y in Icc 0 L, fieldEnergyDensity 𝓕 E B t (pointOfCoord y) :=
    integral_nonneg fun y => fieldEnergyDensity_nonneg 𝓕 E B t _
  rw [equilibriumDeviation, equilibriumDeviation, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (le_mul_of_one_le_left hW hC1)
  have hk := (hG i).pos
  have hK := (hG i).pos'
  have hdev := integrable_deviation (s i) (hG i) L (hf i) t
  simp only [distributionDeviation]
  rw [← integral_const_mul]
  refine setIntegral_mono (hdev (k i)).2 ((hdev (K i)).2.const_mul C) fun y => ?_
  simp only
  rw [← integral_const_mul]
  refine integral_mono ((hdev (k i)).1 y) (((hdev (K i)).1 y).const_mul C) fun v => ?_
  have h1 : 0 ≤ max ((s i).kineticEnergy v - e₀ i) 0 * f i t (pointOfCoord y) v :=
    mul_nonneg (le_max_right _ _) (hpos i _ v)
  have h2 := sq_nonneg (f i t (pointOfCoord y) v - energyDistribution (s i) (G i) v)
  have h3 : (f i t (pointOfCoord y) v - energyDistribution (s i) (G i) v) ^ 2 / (2 * k i) ≤
      C * ((f i t (pointOfCoord y) v - energyDistribution (s i) (G i) v) ^ 2 / (2 * K i)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hC i) h2]
  simp only [mul_add]
  exact add_le_add h3 (le_mul_of_one_le_left h1 hC1)

/-- **Lyapunov stability for the Vlasov–Maxwell system.** The deviation from the equilibrium at the
time `t` is at most `C` times the deviation at any other time `t'`, where `C` is a bound for the
ratios `K / k`. -/
lemma IsVlasovMaxwellSolution.equilibriumDeviation_le_mul (h : IsVlasovMaxwellSolution 𝓕 s f E B)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hE : ContDiff ℝ 1 ↿E) (hB : ContDiff ℝ 1 ↿B)
    (hL : 0 ≤ L) (hfp : ∀ i t, IsBoxPeriodic 0 L (f i t)) (hEp : ∀ t, IsBoxPeriodic 0 L (E t))
    (hBp : ∀ t, IsBoxPeriodic 0 L (B t)) (hG : ∀ i, IsEnergyProfile (G i) (e₀ i) (k i) (K i))
    {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ i, K i ≤ C * k i) (t t' : Time)
    (hpos : ∀ i x v, 0 ≤ f i t' x v) : equilibriumDeviation 𝓕 s G e₀ K L f E B t ≤
      C * equilibriumDeviation 𝓕 s G e₀ K L f E B t' :=
  (h.equilibriumDeviation_le hf hE hB hL hfp hEp hBp hG t t').trans
    (Plasma.equilibriumDeviation_le_mul hf hG hC1 hC t' hpos)

/-- **Lyapunov stability for the Vlasov–Poisson system.** The deviation from the equilibrium at the
time `t` is at most `C` times the deviation at any other time `t'`, where `C` is a bound for the
ratios `K / k`. -/
lemma IsPeriodicVlasovPoissonSolution.equilibriumDeviation_le_mul {ρ₀ : ℝ}
    {φ : Time → Space → ℝ} (h : IsPeriodicVlasovPoissonSolution 𝓕 s ρ₀ L f φ)
    (hf : ∀ i, HasBoundedVelocities (f i) R) (hφ : ContDiff ℝ 3 ↿φ) (hL : 0 ≤ L)
    (hG : ∀ i, IsEnergyProfile (G i) (e₀ i) (k i) (K i)) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ i, K i ≤ C * k i) (t t' : Time) (hpos : ∀ i x v, 0 ≤ f i t' x v) :
    equilibriumDeviation 𝓕 s G e₀ K L f (electrostaticField φ) 0 t ≤
      C * equilibriumDeviation 𝓕 s G e₀ K L f (electrostaticField φ) 0 t' :=
  (h.equilibriumDeviation_le hf hφ hL hG t t').trans
    (Plasma.equilibriumDeviation_le_mul hf hG hC1 hC t' hpos)

end Plasma
