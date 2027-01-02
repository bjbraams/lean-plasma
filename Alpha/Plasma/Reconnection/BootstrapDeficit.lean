/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Reconnection.NeoclassicalTearing
public import Alpha.Plasma.Transport.BananaCurrent
import Mathlib.Analysis.Calculus.MeanValue
/-!

# The deficit of the bootstrap current in a magnetic island

The current that is missing where an island flattens the pressure.

## i. Overview

The bootstrap current of a torus in the banana regime is proportional to the gradients of the
density and the temperature. In a magnetic island the transport along the field lines makes the
pressure a function of the flux surfaces of the island, `p(Ω)` with `-1 < Ω < 1` inside the
separatrix. If there are no sources in the island then the flux `K(Ω) p'(Ω)` through the closed
surfaces is constant, where `K > 0` is the product of the area and the diffusivity. The area is zero
at the O-point `Ω = -1`, and therefore the flux is zero. The pressure is constant in the island.

The kinetic equation then gives the missing current density. With the notation of
`Plasma.IsBananaSystem.current_eq`, the currents with and without the gradients `A₁` and `A₂`, at
the same electric field, differ by

`j B₀ = -f I n T (L₁ A₁ + L₂ A₂)`,

where `f` is the effective trapped fraction, `B₀` the mean field strength and `L₁ ≥ 1`. The growth
rate of an island of the full width `w` is

`dw/dt = C (η / μ₀) (Δ' + β / w)`, `β = 64 μ₀ f I n T (L₁ A₁ + L₂ A₂) / (3 π a B₀)`,

where `a > 0` is the second derivative of the equilibrium flux. The current density is counted along
the mean magnetic field `B₀`, and the field across it is `e ⨯ ∇ψ` with `e` the direction of `B₀`. In
the model with a finite width `w_d` below which the pressure is not flattened, a mode with `Δ' < 0`
has growing islands if and only if `β > 2 |Δ'| w_d`. Without a gradient of the temperature, `β` is
at least `64 μ₀ f I n T A₁ / (3 π a B₀)` if this is positive.

The deficit is uniform in the island, as in `Plasma.integral_deficit_eq`. The response of the
trapped particles to the island itself, the polarization current and the calculation of `w_d` are
not included.

## ii. Key results

- `Plasma.pressure_const_of_no_source` : The pressure is constant inside an island without sources.
- `Plasma.bootstrapCoefficient`, `Plasma.one_le_pressureCoefficient` : The coefficients of the
  gradients.
- `Plasma.bootstrap_deficit_eq` : The missing current.
- `Plasma.bootstrapDrive`, `Plasma.rutherford_growth_bootstrap` : The growth rate.
- `Plasma.exists_growing_island_iff`, `Plasma.exists_growing_island_of_pressure` : Conditions for
  growing islands.

## iii. Table of contents

- A. The pressure in the island
- B. The missing current
- C. The growth of the island

## iv. References

* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
* R. J. La Haye, Neoclassical tearing modes and their control. [ref: lahaye_2006]
* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open MeasureTheory Set Filter Topology

/-!

## A. The pressure in the island

-/

/-- Let the flux `K p'` through the surfaces inside the separatrix be constant, with `K > 0`. At the
O-point `Ω = -1` the coefficient `K` tends to zero and the gradient `p'` is bounded. Then the
pressure is constant inside the separatrix. -/
lemma pressure_const_of_no_source {K p p' : ℝ → ℝ} (hK : ∀ Ω ∈ Ioo (-1 : ℝ) 1, 0 < K Ω)
    (hK0 : Tendsto K (𝓝[>] (-1)) (𝓝 0)) (hp : ∀ Ω ∈ Ioo (-1 : ℝ) 1, HasDerivAt p (p' Ω) Ω)
    (hb : ∃ C, ∀ Ω ∈ Ioo (-1 : ℝ) 1, |p' Ω| ≤ C)
    (hflux : ∀ Ω ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun Ω => K Ω * p' Ω) 0 Ω) :
    ∀ Ω₁ ∈ Ioo (-1 : ℝ) 1, ∀ Ω₂ ∈ Ioo (-1 : ℝ) 1, p Ω₁ = p Ω₂ := by
  have hconst {f : ℝ → ℝ} (hf : ∀ Ω ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 Ω) :
      ∀ Ω₁ ∈ Ioo (-1 : ℝ) 1, ∀ Ω₂ ∈ Ioo (-1 : ℝ) 1, f Ω₁ = f Ω₂ := by
    intro Ω₁ h₁ Ω₂ h₂
    have h := (convex_Ioo (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun x hx => (hf x hx).hasDerivWithinAt) (fun x _ => by simp) h₂ h₁
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have hlim : Tendsto (fun Ω => K Ω * p' Ω) (𝓝[>] (-1)) (𝓝 0) := by
    obtain ⟨C, hC⟩ := hb
    have hmem : ∀ᶠ Ω in 𝓝[>] (-1 : ℝ), Ω ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    refine squeeze_zero_norm' ?_ (by simpa using hK0.mul_const C)
    filter_upwards [hmem] with Ω hΩ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hK Ω hΩ)]
    exact mul_le_mul_of_nonneg_left (hC Ω hΩ) (hK Ω hΩ).le
  refine hconst fun Ω hΩ => ?_
  have h0 : K Ω * p' Ω = 0 := by
    have hmem : ∀ᶠ Ω' in 𝓝[>] (-1 : ℝ), K Ω' * p' Ω' = K Ω * p' Ω := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with Ω' hΩ'
      exact hconst hflux Ω' hΩ' Ω hΩ
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hmem.mono fun _ h => h.symm)) hlim
  rw [← (mul_eq_zero.mp h0).resolve_left (hK Ω hΩ).ne']
  exact hp Ω hΩ

/-!

## B. The missing current

-/

/-- The coefficient of the gradient `A₁` in the bootstrap current. -/
noncomputable def pressureCoefficient (m T f : ℝ) (ν₁ ν₂ : ℝ → ℝ) : ℝ :=
  1 + (1 - f) * (∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T) *
    (∫ v, ν₁ v ∂speedMeasure m T) / restoringDeterminant m T f ν₁ ν₂

/-- The coefficient of the gradient `A₂` of the temperature in the bootstrap current. -/
noncomputable def temperatureCoefficient (m T f : ℝ) (ν₁ ν₂ : ℝ → ℝ) : ℝ :=
  (1 - f) * (∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T) *
    (∫ v, ν₁ v * energyDeviation m T v ∂speedMeasure m T) / restoringDeterminant m T f ν₁ ν₂

/-- The combination `f I n T (L₁ A₁ + L₂ A₂)` of the gradients. The bootstrap current `⟨J B⟩` is the
negative of this quantity. -/
noncomputable def bootstrapCoefficient (I n m T f : ℝ) (ν₁ ν₂ : ℝ → ℝ) (A₁ A₂ : ℝ) : ℝ :=
  f * I * (n * T) * (pressureCoefficient m T f ν₁ ν₂ * A₁ + temperatureCoefficient m T f ν₁ ν₂ * A₂)

variable {α : Type*} [MeasurableSpace α] {σ : Measure α} [IsProbabilityMeasure σ] {B : α → ℝ}
  {Bmin Bmax I n m q T : ℝ} {ν₁ ν₂ : ℝ → ℝ} {A₁ A₂ E W W' : ℝ} {g g' : ℝ → ℝ → ℝ}

/-- The collisions of the particles with each other increase the coefficient of `A₁`. It is at least
one, the value for collisions with the heavy particles only. -/
lemma one_le_pressureCoefficient (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T) {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    1 ≤ pressureCoefficient m T f ν₁ ν₂ := by
  have hD := restoringDeterminant_pos hν hpos h0
  have hR : 0 ≤ ∫ v, ν₁ v / (ν₁ v + ν₂ v) ∂speedMeasure m T := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_speedMeasure_pos m T] with v hv
    exact div_nonneg (hν.nonneg₁ v hv) (hν.add_pos hv).le
  have h2 := sub_nonneg.mpr h1
  rw [pressureCoefficient, le_add_iff_nonneg_right]
  positivity

/-- The current with the gradients `A₁` and `A₂` minus the current at the same electric field
without gradients. This is the current that is missing where the pressure and the temperature are
constant. -/
lemma bootstrap_deficit_eq (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m) (hT : 0 < T)
    (hq : q ≠ 0) (hn : n ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T)
    (hs : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g)
    (hs' : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ 0 0 E W' g') :
    parallelCurrent σ B Bmax I n m q T A₁ A₂ g - parallelCurrent σ B Bmax I n m q T 0 0 g' =
      -bootstrapCoefficient I n m T (effectiveTrappedFraction σ B Bmax) ν₁ ν₂ A₁ A₂ := by
  rw [hs.current_eq h hm hT hq hn hν hpos rfl rfl rfl,
    hs'.current_eq h hm hT hq hn hν hpos rfl rfl rfl, bootstrapCoefficient, pressureCoefficient,
    temperatureCoefficient]
  ring

/-!

## C. The growth of the island

-/

/-- The coefficient `β` in the growth rate `Δ' + β / w` for the bootstrap current `⟨J B⟩ = -G`, the
mean field strength `B₀` and the second derivative `a` of the equilibrium flux. -/
noncomputable def bootstrapDrive (𝓕 : FreeSpace) (a B₀ G : ℝ) : ℝ :=
  64 * 𝓕.μ₀ * G / (3 * Real.pi * a * B₀)

/-- The growth of an island in which the pressure and the temperature are constant. The current that
responds to the electric field satisfies the assumptions of Rutherford's law. Outside the island the
plasma has in addition the bootstrap current that follows from the kinetic equation. -/
lemma rutherford_growth_bootstrap (h : IsSurfaceFieldStrength B Bmin Bmax) (hm : 0 < m)
    (hT : 0 < T) (hq : q ≠ 0) (hn : n ≠ 0) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T)
    (hs : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ A₁ A₂ E W g)
    (hs' : IsBananaSystem σ B Bmax I n m q T ν₁ ν₂ 0 0 E W' g')
    {𝓕 : FreeSpace} {a b' η Δ' B₀ t : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {J : ℝ → ℝ} (hB₀ : B₀ ≠ 0)
    (ha : 0 < a) (hη : 0 < η) (hb : 0 < b t) (hb' : HasDerivAt b b' t)
    (hφ : ∀ x α, islandFunction a (b t) x α ≠ b t →
      DifferentiableAt ℝ (Function.uncurry φ) (x, α))
    (hper : ∀ x ≠ 0, φ x (-Real.pi) = φ x Real.pi)
    (hohm : ∀ x α, islandFunction a (b t) x α ≠ b t → -(b' * Real.cos α) +
      (deriv (fun x => φ x α) x * deriv (fun α => islandFunction a (b t) x α) α -
        deriv (φ x) α * deriv (fun x => islandFunction a (b t) x α) x) =
          η * J (islandFunction a (b t) x α / b t))
    (hmatch : (∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
        𝓕.μ₀ * J (islandFunction a (b t) x α / b t)) +
      (∫ α in Ioc (-Real.pi) Real.pi, Real.cos α * ∫ x,
        {x | islandFunction a (b t) x α / b t < 1}.indicator (fun _ => 𝓕.μ₀ *
          ((parallelCurrent σ B Bmax I n m q T 0 0 g' -
            parallelCurrent σ B Bmax I n m q T A₁ A₂ g) / B₀)) x) = -(Real.pi * (Δ' * b t))) :
    HasDerivAt (fun t => 2 * islandHalfWidth a (b t))
      (√2 * Real.pi / rutherfordIntegral * (η / 𝓕.μ₀ * (Δ' + bootstrapDrive 𝓕 a B₀
        (bootstrapCoefficient I n m T (effectiveTrappedFraction σ B Bmax) ν₁ ν₂ A₁ A₂) /
          (2 * islandHalfWidth a (b t))))) t := by
  have hμ := 𝓕.μ₀_pos
  have hdef := bootstrap_deficit_eq h hm hT hq hn hν hpos hs hs'
  set G := bootstrapCoefficient I n m T (effectiveTrappedFraction σ B Bmax) ν₁ ν₂ A₁ A₂
  have e1 : (parallelCurrent σ B Bmax I n m q T 0 0 g' -
      parallelCurrent σ B Bmax I n m q T A₁ A₂ g) / B₀ = -(-G / B₀) := by
    rw [← hdef]
    ring
  rw [e1] at hmatch
  refine (rutherford_growth_deficit ha hη hb hb' hφ hper hohm hmatch).congr_deriv ?_
  have e2 : -(64 * 𝓕.μ₀ * (-G / B₀) / (3 * Real.pi * a)) = bootstrapDrive 𝓕 a B₀ G := by
    rw [bootstrapDrive]
    field_simp
  rw [e2]

/-- In the model with the width `w_d` a mode with `Δ' < 0` has growing islands if and only if the
bootstrap current outside the island exceeds a threshold. -/
lemma exists_growing_island_iff {𝓕 : FreeSpace} {a B₀ Δ' wd G : ℝ} (ha : 0 < a) (hB₀ : 0 < B₀)
    (hΔ : Δ' < 0) (hwd : 0 < wd) :
    (∃ w > 0, 0 < neoclassicalGrowth Δ' (bootstrapDrive 𝓕 a B₀ G) wd w) ↔
      3 * Real.pi * a * B₀ * |Δ'| * wd / (32 * 𝓕.μ₀) < G := by
  have hμ := 𝓕.μ₀_pos
  have hπ := Real.pi_pos
  rw [exists_neoclassicalGrowth_pos_iff hΔ hwd, bootstrapDrive, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Without a gradient of the temperature the threshold is exceeded if the bootstrap current
`f I n T A₁` for collisions with the heavy particles only exceeds it. -/
lemma exists_growing_island_of_pressure {𝓕 : FreeSpace} {a B₀ Δ' wd f : ℝ} (ha : 0 < a)
    (hB₀ : 0 < B₀) (hΔ : Δ' < 0) (hwd : 0 < wd) (hν : IsCollisionFrequency m T ν₁ ν₂)
    (hpos : 0 < ∫ v, ν₁ v ∂speedMeasure m T) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (hG : 3 * Real.pi * a * B₀ * |Δ'| * wd / (32 * 𝓕.μ₀) < f * I * (n * T) * A₁) :
    ∃ w > 0, 0 < neoclassicalGrowth Δ'
      (bootstrapDrive 𝓕 a B₀ (bootstrapCoefficient I n m T f ν₁ ν₂ A₁ 0)) wd w := by
  have hμ := 𝓕.μ₀_pos
  rw [exists_growing_island_iff ha hB₀ hΔ hwd]
  refine hG.trans_le ?_
  have h2 := one_le_pressureCoefficient hν hpos h0 h1
  have hπ := Real.pi_pos
  have h3 : 0 ≤ f * I * (n * T) * A₁ := by
    refine le_trans ?_ hG.le
    positivity
  rw [bootstrapCoefficient, mul_zero, add_zero]
  calc f * I * (n * T) * A₁ ≤ f * I * (n * T) * A₁ * pressureCoefficient m T f ν₁ ν₂ :=
        le_mul_of_one_le_right h3 h2
    _ = _ := by ring

end Plasma
