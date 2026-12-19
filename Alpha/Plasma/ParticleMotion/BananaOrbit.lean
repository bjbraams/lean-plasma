/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.ClassicalMechanics.ChargedParticle.BouncePeriod
public import Alpha.ClassicalMechanics.Pendulum.SimplePendulum.PeriodIntegral
public import Alpha.Plasma.ParticleMotion.TokamakOrbit
/-!

# Bounce frequency and width of banana orbits

The bounce motion of trapped particles at large aspect ratio.

## i. Overview

In a tokamak with circular flux surfaces and small inverse aspect ratio `ε` the field strength is
`B ≈ B₀ (1 - ε cos θ)`, and the arclength along a field line is `l = L θ` with the connection length
`L = q R₀`, where `q` is the safety factor and `R₀` the major radius. A guiding center with the
kinetic energy `E` and the magnetic moment `μ` has the parallel velocity

`v² = (4 ε μ B₀ / m) (k - sin² (θ / 2))`, `k = (E - μ B₀ (1 - ε)) / (2 ε μ B₀)`.

Particles with `0 < k < 1` are trapped and those with `k > 1` are passing. The bounce time and the
transit time are complete elliptic integrals,

`τ_b = 4 L √(m / (ε μ B₀)) K(k)`, `τ_t = 2 L √(m / (ε μ B₀)) K(1 / k) / √k`.

The canonical toroidal momentum is constant. To first order in the displacement `r - r₀` from the
turning points this is `m R₀ v + q_s R₀ B_θ (r - r₀) = 0` with the charge `q_s` and the poloidal
field `B_θ = ε B₀ / q`. The orbit of a trapped particle has the form of a banana with the full width
`2 m v₀ / (|q_s| B_θ)`, where `v₀` is the parallel speed on the outer side.

Let `v_t` be the speed `√(2 E / m)` and `ρ = m v_t / (|q_s| B₀)` the gyroradius in the field `B₀`.
For `ε ≤ 1 / 2` and `k` between `k₁ > 0` and `k₂ < 1` there are two-sided bounds

`√((1 - k₂) / 3) √ε v_t / L ≤ ω_b ≤ √ε v_t / L`, `4 √(k₁ / 3) q ρ / √ε ≤ Δ_b ≤ 4 q ρ / √ε`

for the bounce frequency `ω_b = 2 π / τ_b` and the full width `Δ_b`.

## ii. Key results

- `Plasma.bananaParameter` : The trapping parameter `k`.
- `Plasma.bouncePeriod_banana` : The bounce time in terms of the integral of a pendulum.
- `Plasma.bouncePeriod_trapped`, `Plasma.transitTime_passing` : The elliptic integrals.
- `Plasma.tendsto_bouncePeriod_deeplyTrapped`, `Plasma.tendsto_transitTime_barelyPassing` : Limits.
- `Plasma.bananaOrbit_radii` : The full width of the orbit.
- `Plasma.bounceFrequency_mem_Icc`, `Plasma.bananaOrbitWidth_mem_Icc` : The two-sided bounds.

## iii. Table of contents

- A. The parallel velocity
- B. The bounce time and the transit time
- C. The width of the orbit
- D. Two-sided bounds

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics.SimplePendulum

open ClassicalMechanics

open MeasureTheory Set Filter Topology Real

/-!

## A. The parallel velocity

-/

/-- The field strength `B₀ (1 - ε cos (l / L))` of leading order in the inverse aspect ratio. -/
noncomputable def largeAspectField (B₀ ε L l : ℝ) : ℝ := B₀ * (1 - ε * Real.cos (l / L))

/-- The trapping parameter `(E - μ B₀ (1 - ε)) / (2 ε μ B₀)`. It is zero for a particle at rest at
the minimum of the field strength and one at the boundary between trapped and passing particles. -/
noncomputable def bananaParameter (μ B₀ ε E : ℝ) : ℝ :=
  (E - μ * B₀ * (1 - ε)) / (2 * ε * μ * B₀)

/-- The field `B₀ / (1 + ε cos θ)` differs from `B₀ (1 - ε cos θ)` by at most `B₀ ε² / (1 - ε)`. -/
lemma abs_tokamakField_sub_largeAspectField_le {B₀ ε : ℝ} (hB : 0 ≤ B₀) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (L l : ℝ) :
    |tokamakField B₀ ε L l - largeAspectField B₀ ε L l| ≤ B₀ * (ε ^ 2 / (1 - ε)) := by
  have h1 := Real.abs_cos_le_one (l / L)
  have h2 : 1 - ε ≤ 1 + ε * Real.cos (l / L) := by
    nlinarith [(abs_le.mp h1).1]
  have h3 : 0 < 1 - ε := by linarith
  have h4 : tokamakField B₀ ε L l - largeAspectField B₀ ε L l =
      B₀ * ((ε * Real.cos (l / L)) ^ 2 / (1 + ε * Real.cos (l / L))) := by
    have : 1 + ε * Real.cos (l / L) ≠ 0 := by linarith
    rw [tokamakField, largeAspectField]
    field_simp
    ring
  have h5 : (ε * Real.cos (l / L)) ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg ε) (Real.cos_sq_le_one _)
  rw [h4, abs_of_nonneg (mul_nonneg hB (div_nonneg (sq_nonneg _) (by linarith)))]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (sq_nonneg ε) h5 h3 h2) hB

variable {m μ B₀ ε L E : ℝ}

/-- The kinetic energy of the parallel motion is `2 ε μ B₀ (k - sin² (θ / 2))`. -/
lemma sub_largeAspectField (hμ : μ ≠ 0) (hB : B₀ ≠ 0) (hε : ε ≠ 0) (l : ℝ) :
    E - effectivePotential μ 0 (largeAspectField B₀ ε L) 0 l =
      2 * ε * μ * B₀ * (bananaParameter μ B₀ ε E - Real.sin (l / L / 2) ^ 2) := by
  have h1 : Real.cos (l / L) = 1 - 2 * Real.sin (l / L / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (l / L / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    linarith [Real.sin_sq_add_cos_sq (l / L / 2)]
  rw [effectivePotential, largeAspectField, bananaParameter, h1]
  field_simp
  ring

/-- The parallel speed is `√(4 ε μ B₀ / m) √(k - sin² (θ / 2))`. -/
lemma parallelSpeed_largeAspect (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (l : ℝ) :
    parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) E l =
      √(4 * ε * μ * B₀ / m) * √(bananaParameter μ B₀ ε E - Real.sin (l / L / 2) ^ 2) := by
  rw [parallelSpeed, sub_largeAspectField hμ.ne' hB.ne' hε.ne', ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-!

## B. The bounce time and the transit time

-/

/-- The bounce period over the interval `-π L ≤ l ≤ π L` is `L √(m / (ε μ B₀))` times the period
integral of a pendulum. -/
lemma bouncePeriod_banana (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (hL : 0 < L) :
    bouncePeriod m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) (-(Real.pi * L))
        (Real.pi * L) E =
      L * √(m / (ε * μ * B₀)) * pendulumIntegral (bananaParameter μ B₀ ε E) := by
  have hπ := Real.pi_pos
  have hs : (√(4 * ε * μ * B₀ / m))⁻¹ = √(m / (ε * μ * B₀)) / 2 := by
    rw [← Real.sqrt_inv, inv_div, show m / (4 * ε * μ * B₀) = m / (ε * μ * B₀) / 2 ^ 2 by
      field_simp; norm_num, Real.sqrt_div (by positivity), Real.sqrt_sq two_pos.le]
  rw [bouncePeriod]
  simp only [parallelSpeed_largeAspect hm hμ hB hε, mul_inv]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith),
    intervalIntegral.integral_comp_div
      (fun θ => (√(bananaParameter μ B₀ ε E - Real.sin (θ / 2) ^ 2))⁻¹) hL.ne',
    neg_div, mul_div_cancel_right₀ _ hL.ne', intervalIntegral.integral_of_le (by linarith),
    ← pendulumIntegral, hs, smul_eq_mul]
  ring

/-- The bounce time of a trapped particle is `4 L √(m / (ε μ B₀)) K(k)`. -/
lemma bouncePeriod_trapped (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (hL : 0 < L)
    (hk0 : 0 < bananaParameter μ B₀ ε E) (hk1 : bananaParameter μ B₀ ε E < 1) :
    bouncePeriod m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) (-(Real.pi * L))
        (Real.pi * L) E =
      4 * L * √(m / (ε * μ * B₀)) * completeEllipticK (bananaParameter μ B₀ ε E) := by
  rw [bouncePeriod_banana hm hμ hB hε hL, pendulumIntegral_of_lt_one hk0 hk1]
  ring

/-- The transit time `∫ dl / |v|` over one turn in the poloidal angle. -/
noncomputable def transitTime (m μ B₀ ε L E : ℝ) : ℝ :=
  ∫ l in Icc (-(Real.pi * L)) (Real.pi * L),
    (parallelSpeed m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0) E l)⁻¹

/-- The transit time is one half of `L √(m / (ε μ B₀))` times the period integral of a pendulum. -/
lemma transitTime_eq (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (hL : 0 < L) :
    transitTime m μ B₀ ε L E =
      L * √(m / (ε * μ * B₀)) * pendulumIntegral (bananaParameter μ B₀ ε E) / 2 := by
  rw [← bouncePeriod_banana hm hμ hB hε hL, bouncePeriod, transitTime,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The transit time of a passing particle is `2 L √(m / (ε μ B₀)) K(1 / k) / √k`. -/
lemma transitTime_passing (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (hL : 0 < L)
    (hk : 1 < bananaParameter μ B₀ ε E) :
    transitTime m μ B₀ ε L E = 2 * L * √(m / (ε * μ * B₀)) *
      (completeEllipticK (1 / bananaParameter μ B₀ ε E) / √(bananaParameter μ B₀ ε E)) := by
  rw [transitTime_eq hm hμ hB hε hL, pendulumIntegral_of_one_lt hk]
  ring

/-- The trapping parameter as a function of the energy maps the energies above a value to the
parameters above the corresponding value. -/
private lemma tendsto_bananaParameter (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (E₀ : ℝ) :
    Tendsto (bananaParameter μ B₀ ε) (𝓝[>] E₀) (𝓝[>] (bananaParameter μ B₀ ε E₀)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (bananaParameter μ B₀ ε) := by
      unfold bananaParameter
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with E hE
    exact div_lt_div_of_pos_right (by linarith [mem_Ioi.mp hE]) (by positivity)

/-- The bounce time of deeply trapped particles. If the energy tends to the minimum `μ B₀ (1 - ε)`
of the effective potential then the bounce time tends to `2 π L √(m / (ε μ B₀))`. -/
lemma tendsto_bouncePeriod_deeplyTrapped (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε)
    (hL : 0 < L) :
    Tendsto (fun E => bouncePeriod m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0)
        (-(Real.pi * L)) (Real.pi * L) E) (𝓝[>] (μ * B₀ * (1 - ε)))
      (𝓝 (2 * Real.pi * L * √(m / (ε * μ * B₀)))) := by
  have h1 := tendsto_bananaParameter hμ hB hε (μ * B₀ * (1 - ε))
  rw [show bananaParameter μ B₀ ε (μ * B₀ * (1 - ε)) = 0 by simp [bananaParameter]] at h1
  have h2 := (tendsto_pendulumIntegral_zero.comp h1).const_mul (L * √(m / (ε * μ * B₀)))
  rw [show L * √(m / (ε * μ * B₀)) * (2 * Real.pi) = 2 * Real.pi * L * √(m / (ε * μ * B₀)) by
    ring] at h2
  exact h2.congr fun E => (bouncePeriod_banana hm hμ hB hε hL).symm

/-- The transit time of barely passing particles. If the energy decreases to the maximum
`μ B₀ (1 + ε)` of the effective potential then the transit time divided by `L √(m / (ε μ B₀))` is
`2 log (4 / √(1 - 1 / k)) / √k` up to a term that tends to zero. -/
lemma tendsto_transitTime_barelyPassing (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε)
    (hL : 0 < L) :
    Tendsto (fun E => √(bananaParameter μ B₀ ε E) *
        (transitTime m μ B₀ ε L E / (L * √(m / (ε * μ * B₀)))) -
          2 * Real.log (4 / √(1 - 1 / bananaParameter μ B₀ ε E)))
      (𝓝[>] (μ * B₀ * (1 + ε))) (𝓝 0) := by
  have h1 := tendsto_bananaParameter hμ hB hε (μ * B₀ * (1 + ε))
  rw [show bananaParameter μ B₀ ε (μ * B₀ * (1 + ε)) = 1 by
    rw [bananaParameter, div_eq_one_iff_eq (by positivity)]
    ring] at h1
  have h2 := (tendsto_pendulumIntegral_sub_log_right.comp h1).div_const 2
  rw [zero_div] at h2
  refine h2.congr fun E => ?_
  have h3 : 0 < √(m / (ε * μ * B₀)) := Real.sqrt_pos.mpr (by positivity)
  rw [transitTime_eq hm hμ hB hε hL, Function.comp_apply]
  field_simp
  ring

/-!

## C. The width of the orbit

-/

/-- The full width `2 m v₀ / (|q| B_θ)` of a banana orbit with the parallel speed
`v₀ = √(4 ε μ B₀ k / m)` on the outer side. The charge is `q`. -/
noncomputable def bananaOrbitWidth (m q Bθ μ B₀ ε E : ℝ) : ℝ :=
  2 * m * √(4 * ε * μ * B₀ / m * bananaParameter μ B₀ ε E) / (|q| * Bθ)

/-- The energy of a particle determines the square of its parallel velocity, which is
`(4 ε μ B₀ / m) (k - sin² (θ / 2))` with the parameter `k` of the orbit. -/
private lemma energy_eq_iff_sq_parallelVelocity (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀)
    (hε : 0 < ε) (θ v : ℝ) :
    m * v ^ 2 / 2 + μ * largeAspectField B₀ ε 1 θ = E ↔
      v ^ 2 = 4 * ε * μ * B₀ / m * (bananaParameter μ B₀ ε E - Real.sin (θ / 2) ^ 2) := by
  have h1 := sub_largeAspectField (L := 1) (E := E) hμ.ne' hB.ne' hε.ne' θ
  rw [div_one, effectivePotential, zero_mul, add_zero] at h1
  have h2 : 4 * ε * μ * B₀ / m * (bananaParameter μ B₀ ε E - Real.sin (θ / 2) ^ 2) =
      2 / m * (E - μ * largeAspectField B₀ ε 1 θ) := by
    rw [h1]
    ring
  rw [h2]
  constructor
  · intro h
    rw [← h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- The conservation of the canonical toroidal momentum determines the parallel velocity as a
function of the distance to the flux surface `r₀`. -/
private lemma toroidalMomentum_eq_zero_iff {q Bθ R₀ r₀ : ℝ} (hm : m ≠ 0) (hR : R₀ ≠ 0) (r v : ℝ) :
    m * R₀ * v + q * (R₀ * Bθ * (r - r₀)) = 0 ↔ v = -(q * Bθ * (r - r₀) / m) := by
  rw [show m * R₀ * v + q * (R₀ * Bθ * (r - r₀)) = R₀ * (m * v + q * Bθ * (r - r₀)) by ring,
    mul_eq_zero, or_iff_right hR, eq_neg_iff_add_eq_zero,
    show m * v + q * Bθ * (r - r₀) = m * (v + q * Bθ * (r - r₀) / m) by field_simp,
    mul_eq_zero, or_iff_right hm]

/-- The minor radii on the orbit of a trapped particle fill an interval of the length
`2 m v₀ / (|q| B_θ)` with the center `r₀`. On the orbit the parallel velocity `v` is determined by
the energy, and `m R₀ v + q R₀ B_θ (r - r₀) = 0` is the conservation of the canonical toroidal
momentum to first order in the distance to the flux surface `r₀` of the turning points. -/
lemma bananaOrbit_radii {q Bθ R₀ r₀ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε)
    (hq : q ≠ 0) (hBθ : 0 < Bθ) (hR : R₀ ≠ 0) (hk0 : 0 < bananaParameter μ B₀ ε E)
    (hk1 : bananaParameter μ B₀ ε E < 1) :
    {r | ∃ θ v, m * v ^ 2 / 2 + μ * largeAspectField B₀ ε 1 θ = E ∧
        m * R₀ * v + q * (R₀ * Bθ * (r - r₀)) = 0} =
      Icc (r₀ - bananaOrbitWidth m q Bθ μ B₀ ε E / 2)
        (r₀ + bananaOrbitWidth m q Bθ μ B₀ ε E / 2) := by
  set k := bananaParameter μ B₀ ε E with hk
  have hc : 0 < 4 * ε * μ * B₀ / m := by positivity
  have hq' : 0 < |q| := abs_pos.mpr hq
  have henergy (θ v : ℝ) := energy_eq_iff_sq_parallelVelocity (E := E) hm hμ hB hε θ v
  have hmom (r v : ℝ) := toroidalMomentum_eq_zero_iff (q := q) (Bθ := Bθ) (r₀ := r₀) hm.ne' hR r v
  have hwidth (r : ℝ) : r ∈ Icc (r₀ - bananaOrbitWidth m q Bθ μ B₀ ε E / 2)
      (r₀ + bananaOrbitWidth m q Bθ μ B₀ ε E / 2) ↔
        (q * Bθ * (r - r₀) / m) ^ 2 ≤ 4 * ε * μ * B₀ / m * k := by
    have h1 : bananaOrbitWidth m q Bθ μ B₀ ε E / 2 =
        m * √(4 * ε * μ * B₀ / m * k) / (|q| * Bθ) := by
      rw [bananaOrbitWidth]
      ring
    rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq_eq_abs, h1, mem_Icc, abs_div,
      abs_mul, abs_mul, abs_of_pos hBθ, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ m,
      mul_comm (|q| * Bθ),
      ← le_div_iff₀ (by positivity), abs_le]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  ext r
  rw [hwidth, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, v, h1, h2⟩
    rw [henergy] at h1
    rw [hmom] at h2
    rw [h2, neg_sq] at h1
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.sin (θ / 2))]) hc.le
  · intro h
    set s := k - (q * Bθ * (r - r₀) / m) ^ 2 / (4 * ε * μ * B₀ / m) with hs
    have h1 : 0 ≤ s := by
      rw [hs, sub_nonneg, div_le_iff₀ hc, mul_comm k]
      exact h
    have h2 : s ≤ 1 := by
      have : 0 ≤ (q * Bθ * (r - r₀) / m) ^ 2 / (4 * ε * μ * B₀ / m) := by positivity
      linarith
    refine ⟨2 * Real.arcsin √s, -(q * Bθ * (r - r₀) / m), ?_, (hmom _ _).mpr rfl⟩
    rw [henergy, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin
      (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr h2), Real.sq_sqrt h1, hs, neg_sq]
    field_simp
    ring

/-!

## D. Two-sided bounds

-/

/-- The magnetic energy `μ B₀` in terms of the energy and the trapping parameter. -/
private lemma energy_eq (hμ : μ ≠ 0) (hB : B₀ ≠ 0) (hε : ε ≠ 0) :
    E = μ * B₀ * (1 - ε + 2 * ε * bananaParameter μ B₀ ε E) := by
  rw [bananaParameter]
  field_simp
  ring

/-- For trapped particles with `ε ≤ 1 / 2` the ratio `E / (μ B₀)` is between `1 / 2` and `3 / 2`. -/
private lemma energy_bounds (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hk0 : 0 < bananaParameter μ B₀ ε E) (hk1 : bananaParameter μ B₀ ε E < 1) :
    μ * B₀ ≤ 2 * E ∧ 2 * E ≤ 3 * (μ * B₀) := by
  have h1 := energy_eq (E := E) hμ.ne' hB.ne' hε.ne'
  have h2 : 0 < μ * B₀ := mul_pos hμ hB
  have h3 : 0 < ε * bananaParameter μ B₀ ε E := mul_pos hε hk0
  have h4 : ε * bananaParameter μ B₀ ε E < ε := mul_lt_of_lt_one_right hε hk1
  constructor <;> rw [h1] <;> nlinarith

/-- Away from the boundary `k = 1` the bounce frequency `2 π / τ_b` of a trapped particle has the
size `√ε v_t / L`, where `v_t = √(2 E / m)` is the speed of the particle and `L = q R₀` the
connection length. The upper bound is valid for all trapped particles. -/
lemma bounceFrequency_mem_Icc {k₂ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hL : 0 < L) (hk0 : 0 < bananaParameter μ B₀ ε E)
    (hk : bananaParameter μ B₀ ε E ≤ k₂) (hk2 : k₂ < 1) :
    2 * Real.pi / bouncePeriod m (effectivePotential μ 0 (largeAspectField B₀ ε L) 0)
        (-(Real.pi * L)) (Real.pi * L) E ∈
      Icc (√((1 - k₂) / 3) * (√ε * √(2 * E / m) / L)) (√ε * √(2 * E / m) / L) := by
  have hπ := Real.pi_pos
  have hk1 := hk.trans_lt hk2
  obtain ⟨e1, e2⟩ := energy_bounds hμ hB hε hε2 hk0 hk1
  obtain ⟨p1, p2⟩ := pendulumIntegral_mem_Icc hk0 hk1
  set P := pendulumIntegral (bananaParameter μ B₀ ε E)
  have hP : 0 < P := by linarith
  have hμB : 0 < μ * B₀ := mul_pos hμ hB
  have hE : 0 < E := by linarith
  have hs : 0 < √(m / (ε * μ * B₀)) := Real.sqrt_pos.mpr (by positivity)
  have hfreq : 2 * Real.pi / (L * √(m / (ε * μ * B₀)) * P) =
      √ε * √(μ * B₀ / m) / L * (2 * Real.pi / P) := by
    have h1 : √(m / (ε * μ * B₀)) = (√ε * √(μ * B₀ / m))⁻¹ := by
      rw [← Real.sqrt_mul hε.le, ← Real.sqrt_inv]
      congr 1
      field_simp
    have h2 : 0 < √ε * √(μ * B₀ / m) :=
      mul_pos (Real.sqrt_pos.mpr hε) (Real.sqrt_pos.mpr (by positivity))
    rw [h1]
    field_simp
  have hsq : 0 < √(1 - k₂) := Real.sqrt_pos.mpr (by linarith)
  rw [bouncePeriod_banana hm hμ hB hε hL, hfreq]
  constructor
  · have h1 : √(2 * E / m) ≤ √3 * √(μ * B₀ / m) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right e2 hm.le
    have h2 : √(1 - k₂) ≤ 2 * Real.pi / P := by
      have h3 : √(1 - k₂) ≤ √(1 - bananaParameter μ B₀ ε E) := Real.sqrt_le_sqrt (by linarith)
      have h4 : 0 < √(1 - bananaParameter μ B₀ ε E) := hsq.trans_le h3
      rw [le_div_iff₀ h4] at p2
      rw [le_div_iff₀ hP]
      calc √(1 - k₂) * P ≤ √(1 - bananaParameter μ B₀ ε E) * P :=
            mul_le_mul_of_nonneg_right h3 hP.le
        _ ≤ 2 * Real.pi := by linarith
    have h5 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    calc √((1 - k₂) / 3) * (√ε * √(2 * E / m) / L)
        ≤ √((1 - k₂) / 3) * (√ε * (√3 * √(μ * B₀ / m)) / L) := by gcongr
      _ = √ε * √(μ * B₀ / m) / L * √(1 - k₂) := by
          rw [Real.sqrt_div (by linarith)]
          field_simp
      _ ≤ _ := by gcongr
  · have h1 : √(μ * B₀ / m) ≤ √(2 * E / m) := Real.sqrt_le_sqrt (by gcongr)
    have h2 : 2 * Real.pi / P ≤ 1 := (div_le_one hP).mpr p1
    calc √ε * √(μ * B₀ / m) / L * (2 * Real.pi / P) ≤ √ε * √(2 * E / m) / L * 1 := by gcongr
      _ = _ := mul_one _

/-- Away from deeply trapped particles the full width of a banana orbit has the size `qs ρ / √ε`.
Here `qs` is the safety factor, the poloidal field is `ε B₀ / qs`, and `ρ = m v_t / (|q| B₀)` is the
gyroradius in the field `B₀` at the speed `v_t = √(2 E / m)`. The upper bound is valid for all
trapped particles. -/
lemma bananaOrbitWidth_mem_Icc {q qs k₁ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hB : 0 < B₀) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hq : q ≠ 0) (hqs : 0 < qs) (hk₁ : 0 < k₁)
    (hk : k₁ ≤ bananaParameter μ B₀ ε E) (hk1 : bananaParameter μ B₀ ε E < 1) :
    bananaOrbitWidth m q (ε * B₀ / qs) μ B₀ ε E ∈
      Icc (4 * √(k₁ / 3) * (qs * (m * √(2 * E / m) / (|q| * B₀)) / √ε))
        (4 * (qs * (m * √(2 * E / m) / (|q| * B₀)) / √ε)) := by
  have hk0 := hk₁.trans_le hk
  obtain ⟨e1, e2⟩ := energy_bounds hμ hB hε hε2 hk0 hk1
  have hμB : 0 < μ * B₀ := mul_pos hμ hB
  have hq' : 0 < |q| := abs_pos.mpr hq
  have hsε : 0 < √ε := Real.sqrt_pos.mpr hε
  have hsε2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set k := bananaParameter μ B₀ ε E with hkdef
  have hwidth : bananaOrbitWidth m q (ε * B₀ / qs) μ B₀ ε E =
      4 * (qs * (m * (√(μ * B₀ / m) * √k) / (|q| * B₀)) / √ε) := by
    have h1 : √(4 * ε * μ * B₀ / m * k) = 2 * √ε * (√(μ * B₀ / m) * √k) := by
      rw [← Real.sqrt_mul (by positivity), show 4 * ε * μ * B₀ / m * k =
        (2 * √ε) ^ 2 * (μ * B₀ / m * k) by rw [mul_pow, hsε2]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [bananaOrbitWidth, ← hkdef, h1]
    nth_rewrite 2 [← hsε2]
    field_simp
    ring
  rw [hwidth]
  constructor
  · have h1 : √(2 * E / m) ≤ √3 * √(μ * B₀ / m) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right e2 hm.le
    have h5 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h2 : √(k₁ / 3) * √(2 * E / m) ≤ √(μ * B₀ / m) * √k := by
      calc √(k₁ / 3) * √(2 * E / m) ≤ √(k₁ / 3) * (√3 * √(μ * B₀ / m)) := by gcongr
        _ = √(μ * B₀ / m) * √k₁ := by
            rw [Real.sqrt_div hk₁.le]
            field_simp
        _ ≤ _ := by gcongr
    calc 4 * √(k₁ / 3) * (qs * (m * √(2 * E / m) / (|q| * B₀)) / √ε)
        = 4 * (qs * (m * (√(k₁ / 3) * √(2 * E / m)) / (|q| * B₀)) / √ε) := by ring
      _ ≤ _ := by gcongr
  · have h1 : √(μ * B₀ / m) * √k ≤ √(2 * E / m) := by
      calc √(μ * B₀ / m) * √k ≤ √(2 * E / m) * 1 := by
            gcongr
            exact Real.sqrt_le_one.mpr hk1.le
        _ = _ := mul_one _
    gcongr

end Plasma
