/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Mathematics.SpecialFunctions.PlasmaDispersionImaginary
public import Alpha.Plasma.Equilibrium.PlasmaBeta
public import Alpha.Plasma.Waves.DoubleAdiabaticWaves
public import Alpha.Plasma.Waves.InductiveResponse
import Alpha.Mathematics.ForMathlib.GaussianFourierMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# The kinetic threshold of the mirror instability

The anisotropy above which a compression of the field grows without oscillation.

## i. Overview

The ions of a plasma have a bi-Maxwellian distribution with a larger temperature across the magnetic
field than along it. A long-wavelength compression of the field with a wavevector that is almost
perpendicular to the field can then grow without oscillation. The electrons are cold and without
inertia. They short-circuit the electric field along the magnetic field, and they do not contribute
to the current along the transverse electric field of the wave. The dispersion function then is that
of the ions in Ampère's law.

The wavevector `λ (k_x, 0, k_z)` and the frequency `λ ω` are proportional to a parameter `λ`. The
dispersion function divided by `λ²` has for `λ → 0` the limit

`k_z² (1 + (β_⊥ - β_∥) / 2) + k_x² (1 + β_⊥ (1 - A (1 + ζ Z(ζ)))) - μ₀ ρ ω² / B²`

with `A = T_⊥ / T_∥`, with `ζ = ω / (k_z v_T∥)` and with the plasma dispersion function `Z`. The
particles that are resonant with the wave, those with a small velocity along the field, contribute
`ζ Z(ζ)`. At vanishing growth rate this term is zero, and the condition for a growing mode at a
small ratio `k_z / k_x` is `A - 1 > 1 / β_⊥`.

The double-adiabatic equations replace this by `A / 6 - 1 > 1 / β_⊥`, which requires `A > 6`.

The threshold is an equivalence for purely growing modes of the limit function. For the exact
dispersion function a growing mode is found above the threshold. That there is none below it is not
proved.

The analysis is restricted to waves with the electric field perpendicular to both the wavevector and
the magnetic field. The coupling to other polarizations is not included.

## ii. Key results

- `Plasma.tendsto_inductiveDispersion` : The long-wavelength limit of the dispersion function.
- `Plasma.exists_mirrorDispersion_eq_zero_iff` : The growing mode for a given direction of the
  wavevector.
- `Plasma.kinetic_mirror_threshold` : The threshold `A - 1 > 1 / β_⊥`.
- `Plasma.eventually_exists_growing_inductiveMode` : Above the threshold the exact dispersion
  function has a zero with positive growth rate at all sufficiently long wavelengths.
- `Plasma.kinetic_mirror_of_mirrorFunction_neg` : The comparison with the double-adiabatic
  threshold.

## iii. Table of contents

- A. Bounds for the resonance integrals
- B. The fundamental harmonics
- C. The long-wavelength limit
- D. The growing mode and its threshold
- E. The growing mode at finite wavelength

## iv. References

* T. H. Stix, Waves in Plasmas, on the susceptibilities of a hot plasma in a magnetic field.
  [ref: stix_1992]
* P. Hunana et al., An introductory guide to fluid models with anisotropic temperatures, part 1, on
  the firehose and mirror thresholds. [ref: hunana_2019]
-/

@[expose] public section

namespace Plasma

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Complex Electromagnetism Filter MeasureTheory Set Topology

variable {m T A kx kz ν Ω : ℝ} {ω : ℂ}

/-!

## A. Bounds for the resonance integrals

-/

/-- The distance of `ω` from a real number is at least the imaginary part of `ω`. -/
private lemma im_le_norm_sub (ω : ℂ) (x : ℝ) : ω.im ≤ ‖ω - x‖ := by
  have h := abs_im_le_norm (ω - x)
  simp only [sub_im, ofReal_im, sub_zero] at h
  exact (le_abs_self _).trans h

/-- A number in the open upper half-plane is different from a real number. -/
private lemma sub_ne_zero_of_im (hω : 0 < ω.im) (x : ℝ) : ω - x ≠ 0 := fun h => by
  have h1 := im_le_norm_sub ω x
  rw [h, norm_zero] at h1
  linarith

/-- The resonant factor in the response is a continuous function of the parallel velocity if the
wave grows. -/
private lemma continuous_parallelResonance_integrand (hω : 0 < ω.im) (A kz ν : ℝ) :
    Continuous fun u : ℝ => (ω + (A - 1) * kz * u) / (ω - ν - kz * u) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
  have h := sub_ne_zero_of_im hω (ν + kz * u)
  push_cast at h
  rwa [sub_sub]

/-- The absolute moment that bounds the resonance integrals. -/
private noncomputable def resonanceBound (m T A kz W : ℝ) : ℝ :=
  ∫ u, maxwellianLine m T u * (W + |(A - 1) * kz| * |u|)

/-- The bound for the numerator of the resonant factor is integrable with the weight of the
Maxwellian. -/
private lemma integrable_resonanceBound (hm : 0 < m) (hT : 0 < T) (A kz W : ℝ) :
    Integrable fun u => maxwellianLine m T u * (W + |(A - 1) * kz| * |u|) := by
  have h3 := ((integrable_maxwellianLine_mul_linear hm hT 0 (|(A - 1) * kz|)).norm)
  have h4 : Integrable fun u => maxwellianLine m T u * (|(A - 1) * kz| * |u|) := by
    refine h3.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [zero_add, ← ofReal_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
      abs_of_nonneg (maxwellianLine_nonneg m T u)]
  refine (((integrable_maxwellianLine hm hT).const_mul W).add h4).congr
    (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  ring

/-- The numerator of the resonant factor grows at most linearly with the parallel velocity. -/
private lemma norm_numerator_le (ω : ℂ) (A kz u : ℝ) :
    ‖ω + (A - 1) * kz * u‖ ≤ ‖ω‖ + |(A - 1) * kz| * |u| := by
  have h1 : ‖((A - 1) * kz * u : ℂ)‖ = |(A - 1) * kz| * |u| := by
    rw [← abs_mul, ← Real.norm_eq_abs, ← norm_real]
    push_cast
    rfl
  exact (norm_add_le _ _).trans (by rw [h1])

/-- The resonance integrals are bounded uniformly in the harmonic. -/
private lemma norm_parallelResonance_le (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im) (A kz ν : ℝ) :
    ‖parallelResonance m T A kz ω ν‖ ≤ resonanceBound m T A kz ‖ω‖ / ω.im := by
  rw [resonanceBound, ← integral_div]
  refine norm_integral_le_of_norm_le ((integrable_resonanceBound hm hT A kz ‖ω‖).div_const _)
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (maxwellianLine_nonneg m T u), norm_div,
    mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (maxwellianLine_nonneg m T u)
  have h := im_le_norm_sub ω (ν + kz * u)
  push_cast at h
  rw [← sub_sub] at h
  exact div_le_div₀ (by positivity) (norm_numerator_le ω A kz u) hω h

/-- A reciprocal at a distance from a resonance. -/
private lemma norm_inv_sub_le {s : ℂ} {l η : ℝ} (hl : 0 < l) (hη : 0 < η) (hs : η ≤ s.im)
    (hν : ν ≠ 0) : ‖(l * s - ν)⁻¹‖ ≤ (1 + ‖s‖ / η) / |ν| := by
  have hd : l * η ≤ ‖(l * s - ν : ℂ)‖ := by
    have h := im_le_norm_sub (l * s) ν
    rw [im_ofReal_mul] at h
    exact (mul_le_mul_of_nonneg_left hs hl.le).trans h
  have hd0 : 0 < ‖(l * s - ν : ℂ)‖ := (mul_pos hl hη).trans_le hd
  have hνp : 0 < |ν| := abs_pos.mpr hν
  rw [norm_inv, le_div_iff₀ hνp, inv_mul_le_iff₀ hd0]
  have h1 : |ν| ≤ ‖(l * s - ν : ℂ)‖ + l * ‖s‖ := by
    have h := norm_sub_le (l * s : ℂ) (l * s - ν)
    rw [sub_sub_cancel, norm_real, Real.norm_eq_abs, norm_mul, norm_real,
      Real.norm_of_nonneg hl.le] at h
    linarith
  have h2 : l * ‖s‖ ≤ ‖(l * s - ν : ℂ)‖ * (‖s‖ / η) := by
    calc l * ‖s‖ = l * η * (‖s‖ / η) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
  linarith

/-- The moments of the Maxwellian distribution of one velocity component exist. -/
private lemma integrable_maxwellianLine_mul_pow (hm : 0 < m) (hT : 0 < T) (N : ℕ) :
    Integrable fun u => maxwellianLine m T u * (1 + |u|) ^ N := by
  have h := (integrable_maxwellianLine_mul hm hT (g := fun u : ℝ => (((1 + |u|) ^ N : ℝ) : ℂ))
    (by fun_prop) (C := 1) (N := N) fun u => by
      rw [norm_real, Real.norm_of_nonneg (by positivity), one_mul]).re
  refine h.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← ofReal_mul]
  exact ofReal_re _

/-- Linear functions of the velocity are bounded by a common multiple of `1 + |u|`. -/
private lemma exists_linear_bound (hω : 0 < ω.im) (A kz : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u : ℝ,
    ‖ω + (A - 1) * kz * u‖ ≤ C * (1 + |u|) ∧ ‖ω - kz * u‖ ≤ C * (1 + |u|) ∧
      1 + ‖ω - kz * u‖ / ω.im ≤ C * (1 + |u|) := by
  set S : ℝ := ‖ω‖ + |(A - 1) * kz| + |kz| with hS
  have hS0 : 0 ≤ S := by positivity
  have hSC : S ≤ S + (1 + S / ω.im) := by
    have : 0 ≤ S / ω.im := by positivity
    linarith
  refine ⟨S + (1 + S / ω.im), by positivity, fun u => ?_⟩
  have hu : 0 ≤ 1 + |u| := by positivity
  have h1 : ‖ω + (A - 1) * kz * u‖ ≤ S * (1 + |u|) := by
    refine (norm_numerator_le ω A kz u).trans ?_
    nlinarith [norm_nonneg ω, abs_nonneg ((A - 1) * kz), abs_nonneg kz, abs_nonneg u,
      mul_nonneg (norm_nonneg ω) (abs_nonneg u), mul_nonneg (abs_nonneg kz) (abs_nonneg u)]
  have h2 : ‖ω - kz * u‖ ≤ S * (1 + |u|) := by
    have h3 := norm_sub_le ω (kz * u)
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h3
    nlinarith [norm_nonneg ω, abs_nonneg ((A - 1) * kz), abs_nonneg kz, abs_nonneg u,
      mul_nonneg (norm_nonneg ω) (abs_nonneg u),
      mul_nonneg (abs_nonneg ((A - 1) * kz)) (abs_nonneg u)]
  have h4 := mul_le_mul_of_nonneg_right hSC hu
  refine ⟨h1.trans h4, h2.trans h4, ?_⟩
  calc 1 + ‖ω - kz * u‖ / ω.im ≤ (1 + |u|) + S * (1 + |u|) / ω.im :=
        add_le_add (by linarith [abs_nonneg u]) (div_le_div_of_nonneg_right h2 hω.le)
    _ = (1 + S / ω.im) * (1 + |u|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hu

/-- The integrand of a resonance integral for a wavevector and a frequency that are proportional to
a parameter `l`. -/
private lemma resonance_integrand_scaled (A kz ν l u : ℝ) (ω : ℂ) :
    ((l * ω : ℂ) + (A - 1) * (l * kz : ℝ) * u) / (l * ω - ν - (l * kz : ℝ) * u) =
      l * (ω + (A - 1) * kz * u) * (l * (ω - kz * u) - ν)⁻¹ := by
  rw [div_eq_mul_inv]
  congr 2 <;> push_cast <;> ring

/-- The resonance integrals of the harmonics other than zero vanish for long wavelengths. -/
private lemma exists_norm_parallelResonance_scaled_le (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im)
    (A kz : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l > 0, ∀ ν : ℝ, ν ≠ 0 →
      ‖parallelResonance m T A (l * kz) (l * ω) ν‖ ≤ l * C / |ν| := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound hω A kz
  refine ⟨∫ u, C ^ 2 * (maxwellianLine m T u * (1 + |u|) ^ 2), integral_nonneg fun u =>
    mul_nonneg (by positivity) (mul_nonneg (maxwellianLine_nonneg m T u) (by positivity)),
    fun l hl ν hν => ?_⟩
  rw [← integral_const_mul, ← integral_div]
  refine norm_integral_le_of_norm_le ((((integrable_maxwellianLine_mul_pow hm hT 2).const_mul
    _).const_mul l).div_const _) (Eventually.of_forall fun u => ?_)
  obtain ⟨h1, -, h3⟩ := hC u
  have him : ω.im ≤ (ω - kz * u).im := by simp
  have h4 := (norm_inv_sub_le hl hω him hν).trans (div_le_div_of_nonneg_right h3 (abs_nonneg ν))
  rw [resonance_integrand_scaled, norm_mul, norm_mul, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg (maxwellianLine_nonneg m T u), Real.norm_of_nonneg hl.le]
  calc _ ≤ maxwellianLine m T u * (l * (C * (1 + |u|)) * (C * (1 + |u|) / |ν|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (maxwellianLine_nonneg m T u)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hl.le) h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The resonance integral of the harmonic zero depends only on the direction of the wavevector and
the ratio of the frequency and the wavenumber. -/
lemma parallelResonance_scaled_zero {l : ℝ} (hl : l ≠ 0) (m T A kz : ℝ) (ω : ℂ) :
    parallelResonance m T A (l * kz) (l * ω) 0 = parallelResonance m T A kz ω 0 := by
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl
  dsimp only
  congr 1
  have h1 : ((l * ω : ℂ) + (A - 1) * (l * kz : ℝ) * u) = l * (ω + (A - 1) * kz * u) := by
    push_cast
    ring
  have h2 : ((l * ω : ℂ) - (0 : ℝ) - (l * kz : ℝ) * u) = l * (ω - (0 : ℝ) - kz * u) := by
    push_cast
    ring
  rw [h1, h2, mul_div_mul_left _ _ hl']

/-!

## B. The fundamental harmonics

-/

/-- The second moment of the product of the linear factors of the resonance integral. -/
private lemma integral_maxwellianLine_mul_mul (hm : 0 < m) (hT : 0 < T) (A kz : ℝ) (ω : ℂ) :
    ∫ u, (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) * (ω - kz * u)) =
      ω ^ 2 - (A - 1) * kz ^ 2 * (T / m) := by
  have hβ : 0 < m / (2 * T) := by positivity
  have hN : √(m / (2 * Real.pi * T)) * √(Real.pi / (m / (2 * T))) = 1 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
    congr 1
    field_simp
  have hN' : (√(m / (2 * Real.pi * T)) : ℂ) * (√(Real.pi / (m / (2 * T))) : ℝ) = 1 := by
    rw [← ofReal_mul, hN, ofReal_one]
  have i0 := integral_cexp_mul_gaussian hβ 0
  have i1 := integral_mul_cexp_mul_gaussian hβ 0
  have i2 := integral_sq_mul_cexp_mul_gaussian hβ 0
  have j0 := integrable_cexp_mul_gaussian hβ 0
  have j1 := integrable_mul_cexp_mul_gaussian hβ 0
  have j2 := integrable_sq_mul_cexp_mul_gaussian hβ 0
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, mul_one,
    sub_zero] at i0 i1 i2 j0 j1 j2
  have he (u : ℝ) : (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) * (ω - kz * u)) =
      (√(m / (2 * Real.pi * T)) : ℂ) * (ω ^ 2 * (Real.exp (-(m / (2 * T)) * u ^ 2) : ℂ) +
        (A - 2) * kz * ω * (u * (Real.exp (-(m / (2 * T)) * u ^ 2) : ℂ)) -
          (A - 1) * kz ^ 2 * ((u : ℂ) ^ 2 * (Real.exp (-(m / (2 * T)) * u ^ 2) : ℂ))) := by
    rw [maxwellianLine]
    push_cast
    ring
  simp only [he]
  rw [integral_const_mul, integral_sub (by exact (j0.const_mul _).add (j1.const_mul _))
    (j2.const_mul _), integral_add (j0.const_mul _) (j1.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, i0, i1, i2]
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hβ1 : (1 / (2 * (m / (2 * T) : ℝ)) : ℂ) = T / m := by
    push_cast
    field_simp
  rw [hβ1]
  linear_combination (ω ^ 2 - (A - 1) * kz ^ 2 * (T / m)) * hN'

/-- The integrand of the resonance integral of a growing wave is integrable. -/
private lemma integrable_parallelResonance_integrand (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im)
    (A kz ν : ℝ) : Integrable fun u : ℝ =>
      (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) / (ω - ν - kz * u)) := by
  refine ((integrable_resonanceBound hm hT A kz ‖ω‖).div_const ω.im).mono'
    ((continuous_ofReal.comp (continuous_maxwellianLine m T)).mul
      (continuous_parallelResonance_integrand hω A kz ν)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (maxwellianLine_nonneg m T u), norm_div,
    mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (maxwellianLine_nonneg m T u)
  have h := im_le_norm_sub ω (ν + kz * u)
  push_cast at h
  rw [← sub_sub] at h
  exact div_le_div₀ (by positivity) (norm_numerator_le ω A kz u) hω h

/-- A positive multiple of the frequency of a growing wave, with the Doppler shift by the velocity
`u`, is not equal to a real frequency `ν`. -/
private lemma scaled_sub_ne_zero {l : ℝ} (hl : 0 < l) (hω : 0 < ω.im) (kz u ν : ℝ) :
    (l * (ω - kz * u) - ν : ℂ) ≠ 0 := by
  refine sub_ne_zero_of_im ?_ ν
  rw [im_ofReal_mul]
  exact mul_pos hl (by simpa using hω)

/-- The sum of the resonance integrals of the harmonics `1` and `-1` as one integral, for a
wavevector and a frequency that are proportional to `l`. A factor `l²` separates. -/
private lemma parallelResonance_pair_eq_integral (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im)
    (Ω A kz : ℝ) {l : ℝ} (hl : 0 < l) : (parallelResonance m T A (l * kz) (l * ω) Ω +
      parallelResonance m T A (l * kz) (l * ω) (-Ω)) / l ^ 2 =
        ∫ u, (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) * (2 * (ω - kz * u) *
          ((l * (ω - kz * u) - Ω)⁻¹ * (l * (ω - kz * u) - (-Ω : ℝ))⁻¹))) := by
  have hlω : 0 < (l * ω : ℂ).im := by
    rw [im_ofReal_mul]
    exact mul_pos hl hω
  have hi (ν : ℝ) := integrable_parallelResonance_integrand hm hT hlω A (l * kz) ν
  rw [parallelResonance, parallelResonance, ← integral_add (hi _) (hi _), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [resonance_integrand_scaled, resonance_integrand_scaled]
  have h1 := scaled_sub_ne_zero hl hω kz u Ω
  have h2 := scaled_sub_ne_zero hl hω kz u (-Ω)
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
  push_cast at h1 h2 ⊢
  generalize (ω - kz * u : ℂ) = s at h1 h2 ⊢
  field_simp
  ring

/-- The limit `l → 0` of the integrand for the sum of the harmonics `1` and `-1` has an explicit
integral. -/
private lemma integral_parallelResonance_pair_limit (hm : 0 < m) (hT : 0 < T) (Ω A kz : ℝ)
    (ω : ℂ) : ∫ u, (maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) * (2 * (ω - kz * u) *
      ((0 - Ω : ℂ)⁻¹ * (0 - (-Ω : ℝ) : ℂ)⁻¹))) =
        -(2 / Ω ^ 2 : ℂ) * (ω ^ 2 - (A - 1) * kz ^ 2 * (T / m)) := by
  rw [← integral_maxwellianLine_mul_mul hm hT, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hinv : (0 - Ω : ℂ)⁻¹ * (0 - (-Ω : ℝ) : ℂ)⁻¹ = -(1 / Ω ^ 2) := by
    rw [← mul_inv, ofReal_neg, zero_sub, zero_sub, neg_neg, neg_mul, inv_neg, ← sq, one_div]
  dsimp only
  rw [hinv]
  ring

/-- The integrand for the sum of the harmonics `1` and `-1` has a bound that does not depend on the
scale `l` of the wavevector and the frequency. -/
private lemma norm_parallelResonance_pair_integrand_le (hω : 0 < ω.im) (hΩ : Ω ≠ 0) {C l u : ℝ}
    (hC0 : 0 ≤ C) (hl : 0 < l) (h1 : ‖ω + (A - 1) * kz * u‖ ≤ C * (1 + |u|))
    (h2 : ‖ω - kz * u‖ ≤ C * (1 + |u|)) (h3 : 1 + ‖ω - kz * u‖ / ω.im ≤ C * (1 + |u|)) :
    ‖(maxwellianLine m T u : ℂ) * ((ω + (A - 1) * kz * u) * (2 * (ω - kz * u) *
      ((l * (ω - kz * u) - Ω)⁻¹ * (l * (ω - kz * u) - (-Ω : ℝ))⁻¹)))‖ ≤
        2 * C ^ 4 / |Ω| ^ 2 * (maxwellianLine m T u * (1 + |u|) ^ 4) := by
  have him : ω.im ≤ (ω - kz * u).im := by simp
  have h4 := (norm_inv_sub_le hl hω him hΩ).trans (div_le_div_of_nonneg_right h3 (abs_nonneg Ω))
  have h5 := (norm_inv_sub_le hl hω him (neg_ne_zero.mpr hΩ)).trans
    (div_le_div_of_nonneg_right h3 (abs_nonneg _))
  rw [abs_neg] at h5
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_real, Complex.norm_two,
    Real.norm_of_nonneg (maxwellianLine_nonneg m T u)]
  calc _ ≤ maxwellianLine m T u * (C * (1 + |u|) * (2 * (C * (1 + |u|)) *
        (C * (1 + |u|) / |Ω| * (C * (1 + |u|) / |Ω|)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (maxwellianLine_nonneg m T u)
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) ?_ (by positivity)
          (by positivity)
        exact mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The reciprocal `(l s - ν)⁻¹` is continuous at `l = 0` for `ν ≠ 0`. -/
private lemma tendsto_inv_scaled_sub (s : ℂ) (hν : ν ≠ 0) :
    Tendsto (fun l : ℝ => (l * s - ν : ℂ)⁻¹) (𝓝[>] 0) (𝓝 (0 - ν : ℂ)⁻¹) := by
  have hc : Continuous fun l : ℝ => (l * s - ν : ℂ) := by fun_prop
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [ofReal_zero, zero_mul] at h0
  exact h0.inv₀ (by simpa using hν)

/-- The sum of the resonance integrals of the harmonics `1` and `-1` is of second order in the
wavenumber. -/
private lemma tendsto_parallelResonance_pair (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im)
    (hΩ : Ω ≠ 0) (A kz : ℝ) :
    Tendsto (fun l : ℝ => (parallelResonance m T A (l * kz) (l * ω) Ω +
      parallelResonance m T A (l * kz) (l * ω) (-Ω)) / l ^ 2) (𝓝[>] 0)
      (𝓝 (-(2 / Ω ^ 2) * (ω ^ 2 - (A - 1) * kz ^ 2 * (T / m)))) := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_bound hω A kz
  rw [← integral_parallelResonance_pair_limit hm hT]
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun l hl =>
    (parallelResonance_pair_eq_integral hm hT hω Ω A kz hl).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => 2 * C ^ 4 / |Ω| ^ 2 * (maxwellianLine m T u * (1 + |u|) ^ 4)) ?_ ?_
    ((integrable_maxwellianLine_mul_pow hm hT 4).const_mul _) ?_
  · refine eventually_mem_nhdsWithin.mono fun l hl => Continuous.aestronglyMeasurable ?_
    have hc (ν : ℝ) : Continuous fun u : ℝ => (l * (ω - kz * u) - ν : ℂ)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun u => scaled_sub_ne_zero hl hω kz u ν
    exact (continuous_ofReal.comp (continuous_maxwellianLine m T)).mul
      ((by fun_prop : Continuous fun u : ℝ => ω + (A - 1) * kz * u).mul
        ((by fun_prop : Continuous fun u : ℝ => 2 * (ω - kz * u)).mul ((hc Ω).mul (hc (-Ω)))))
  · refine eventually_mem_nhdsWithin.mono fun l hl => Eventually.of_forall fun u => ?_
    obtain ⟨h1, h2, h3⟩ := hC u
    exact norm_parallelResonance_pair_integrand_le hω hΩ hC0 hl h1 h2 h3
  · refine Eventually.of_forall fun u => ?_
    exact (((tendsto_inv_scaled_sub _ hΩ).mul
      (tendsto_inv_scaled_sub _ (neg_ne_zero.mpr hΩ))).const_mul _).const_mul _ |>.const_mul _

/-!

## C. The long-wavelength limit

-/

variable {q n Tperp Tpar : ℝ}

/-- The series of the dispersion function converges absolutely for a growing wave. -/
lemma summable_transverse_mul_parallelResonance (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im)
    (A kz b Ω : ℝ) : Summable fun j : ℤ =>
      (besselWeightTransverse b j : ℂ) * parallelResonance m T A kz ω (j * Ω) := by
  refine Summable.of_norm_bounded ((summable_besselWeightTransverse b).norm.mul_right
    (resonanceBound m T A kz ‖ω‖ / ω.im)) fun j => ?_
  rw [norm_mul, norm_real]
  exact mul_le_mul_of_nonneg_left (norm_parallelResonance_le hm hT hω A kz _) (norm_nonneg _)

/-- The parameter `l² β` of the Bessel weights tends to zero from above with the scale `l` of the
wavevector. -/
private lemma tendsto_sq_mul_nhdsGT {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun l : ℝ => l ^ 2 * β) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous fun l : ℝ => l ^ 2 * β := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with l (hl : 0 < l)
    exact mem_Ioi.mpr (by positivity)

/-- The long-wavelength limit of the contribution of the harmonic zero. -/
private lemma tendsto_harmonic_zero {β : ℝ} (hβ : 0 < β) (m T A kz : ℝ) (ω : ℂ) :
    Tendsto (fun l : ℝ => (besselWeightTransverse (l ^ 2 * β) 0 : ℂ) *
      parallelResonance m T A (l * kz) (l * ω) 0 / l ^ 2) (𝓝[>] 0)
        (𝓝 (2 * β * parallelResonance m T A kz ω 0)) := by
  have h1 := (continuous_ofReal.tendsto _).comp
    (tendsto_besselWeightTransverse_zero_div.comp (tendsto_sq_mul_nhdsGT hβ))
  have h2 := h1.mul_const (β * parallelResonance m T A kz ω 0 : ℂ)
  rw [ofReal_ofNat, ← mul_assoc] at h2
  refine h2.congr' (eventually_mem_nhdsWithin.mono fun l hl => ?_)
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hl)
  have hb' : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  simp only [Function.comp_apply]
  rw [parallelResonance_scaled_zero (ne_of_gt hl)]
  push_cast
  field_simp

/-- The long-wavelength limit of the contribution of the harmonics `1` and `-1`. -/
private lemma tendsto_harmonic_one {β : ℝ} (hβ : 0 < β) (hm : 0 < m) (hT : 0 < T)
    (hω : 0 < ω.im) (hΩ : Ω ≠ 0) (A kz : ℝ) :
    Tendsto (fun l : ℝ => (besselWeightTransverse (l ^ 2 * β) 1 : ℂ) *
      ((parallelResonance m T A (l * kz) (l * ω) Ω +
        parallelResonance m T A (l * kz) (l * ω) (-Ω)) / l ^ 2)) (𝓝[>] 0)
      (𝓝 (-((ω ^ 2 - (A - 1) * kz ^ 2 * (T / m)) / Ω ^ 2))) := by
  have h2 := (continuous_ofReal.tendsto _).comp
    (tendsto_besselWeightTransverse_one.comp (tendsto_sq_mul_nhdsGT hβ))
  have h3 := h2.mul (tendsto_parallelResonance_pair hm hT hω hΩ A kz)
  have he : ((1 / 2 : ℝ) : ℂ) * (-(2 / Ω ^ 2) * (ω ^ 2 - (A - 1) * kz ^ 2 * (T / m))) =
      -((ω ^ 2 - (A - 1) * kz ^ 2 * (T / m)) / Ω ^ 2) := by
    push_cast
    ring
  rw [he] at h3
  exact h3

/-- The harmonics other than `0`, `1` and `-1` contribute at most the order `l³`, where `C` is a
bound for the resonance integrals at the scale `l`. -/
private lemma norm_tsum_other_harmonics_le {β l C : ℝ} (hβ : 0 ≤ β) (hl : 0 < l) (hC0 : 0 ≤ C)
    (hΩ : Ω ≠ 0)
    (hC : ∀ ν : ℝ, ν ≠ 0 → ‖parallelResonance m T A (l * kz) (l * ω) ν‖ ≤ l * C / |ν|) :
    ‖∑' j : ↥((({0, 1, -1} : Finset ℤ) : Set ℤ)ᶜ), (besselWeightTransverse (l ^ 2 * β) j : ℂ) *
      parallelResonance m T A (l * kz) (l * ω) (j * Ω)‖ ≤
        5 * (l ^ 2 * β) * (l * C / |Ω|) := by
  obtain ⟨z, hz0, hz, S, hS, hzS⟩ := exists_hasSum_abs_besselWeightTransverse_le
    (b := l ^ 2 * β) (by positivity)
  have hzs : Summable fun j : ↥((({0, 1, -1} : Finset ℤ) : Set ℤ)ᶜ) => z j :=
    hzS.summable.subtype _
  refine (tsum_of_norm_bounded (hzs.hasSum.mul_right (l * C / |Ω|)) fun j => ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · have hj := j.2
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_compl_iff, mem_insert_iff,
      mem_singleton_iff, not_or] at hj
    have hjΩ : ((j : ℤ) : ℝ) * Ω ≠ 0 := mul_ne_zero (by exact_mod_cast hj.1) hΩ
    rw [norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (hz0 _)
    · rw [norm_real]
      exact hz _ hj.1 hj.2.1 hj.2.2
    · refine (hC _ hjΩ).trans ?_
      refine div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hΩ) ?_
      rw [abs_mul]
      have h3 : (1 : ℝ) ≤ |((j : ℤ) : ℝ)| := by
        have h4 := Int.one_le_abs hj.1
        exact_mod_cast h4
      nlinarith [abs_nonneg Ω]
  · exact (hzS.summable.tsum_subtype_le z _ hz0).trans (hzS.tsum_eq.le.trans hS)

/-- The harmonics other than `0`, `1` and `-1` do not contribute in the long-wavelength limit. -/
private lemma tendsto_other_harmonics {β : ℝ} (hβ : 0 < β) (hm : 0 < m) (hT : 0 < T)
    (hω : 0 < ω.im) (hΩ : Ω ≠ 0) (A kz : ℝ) :
    Tendsto (fun l : ℝ => (∑' j : ↥((({0, 1, -1} : Finset ℤ) : Set ℤ)ᶜ),
      (besselWeightTransverse (l ^ 2 * β) j : ℂ) *
        parallelResonance m T A (l * kz) (l * ω) (j * Ω)) / l ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_parallelResonance_scaled_le hm hT hω A kz
  have hg : Tendsto (fun l : ℝ => l * (5 * β * C / |Ω|)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun l : ℝ => l * (5 * β * C / |Ω|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun l (hl : 0 < l) => ?_) hg
  rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ (by positivity)]
  refine (norm_tsum_other_harmonics_le hβ.le hl hC0 hΩ (hC l hl)).trans_eq ?_
  ring

/-- The series over the harmonics, with the harmonics `0`, `1` and `-1` separated. -/
private lemma tsum_harmonics_eq (hm : 0 < m) (hT : 0 < T) (hω : 0 < ω.im) (A kz b Ω : ℝ) :
    ∑' j : ℤ, (besselWeightTransverse b j : ℂ) * parallelResonance m T A kz ω (j * Ω) =
      besselWeightTransverse b 0 * parallelResonance m T A kz ω 0 +
        besselWeightTransverse b 1 *
          (parallelResonance m T A kz ω Ω + parallelResonance m T A kz ω (-Ω)) +
        ∑' j : ↥((({0, 1, -1} : Finset ℤ) : Set ℤ)ᶜ),
          (besselWeightTransverse b j : ℂ) * parallelResonance m T A kz ω (j * Ω) := by
  rw [← (summable_transverse_mul_parallelResonance hm hT hω A kz b Ω).sum_add_tsum_compl
    (s := {0, 1, -1}), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, besselWeightTransverse_neg]
  simp only [Int.cast_zero, zero_mul, Int.cast_one, one_mul, Int.cast_neg, neg_mul]
  ring

/-- The long-wavelength limit of the dispersion function, for a wavevector and a frequency that are
proportional to a parameter `l`. The harmonic zero gives the integral over the velocity along the
magnetic field. The harmonics `1` and `-1` give the polarization drift and the tension of the
anisotropic plasma. The other harmonics do not contribute. -/
lemma tendsto_inductiveDispersion (𝓕 : FreeSpace) (hΩ : Ω ≠ 0) (hm : 0 < m) (hperp : 0 < Tperp)
    (hpar : 0 < Tpar) (hω : 0 < ω.im) (hkx : kx ≠ 0) (q n kz : ℝ) :
    Tendsto (fun l : ℝ => inductiveDispersion 𝓕 q m n Tperp Tpar Ω (l * kx) (l * kz) (l * ω) /
      l ^ 2) (𝓝[>] 0) (𝓝 (kx ^ 2 + kz ^ 2 + 𝓕.μ₀ * n * q ^ 2 / m *
        (2 * (kx ^ 2 * Tperp / (m * Ω ^ 2)) * parallelResonance m Tpar (Tperp / Tpar) kz ω 0 -
          (ω ^ 2 - (Tperp / Tpar - 1) * kz ^ 2 * (Tpar / m)) / Ω ^ 2))) := by
  set A : ℝ := Tperp / Tpar with hA
  set b₁ : ℝ := kx ^ 2 * Tperp / (m * Ω ^ 2) with hb₁
  have hb₁0 : 0 < b₁ := by positivity
  have hb (l : ℝ) : (l * kx) ^ 2 * Tperp / (m * Ω ^ 2) = l ^ 2 * b₁ := by rw [hb₁]; ring
  have hsum := (((tendsto_harmonic_zero hb₁0 m Tpar A kz ω).add
    (tendsto_harmonic_one hb₁0 hm hpar hω hΩ A kz)).add
      (tendsto_other_harmonics hb₁0 hm hpar hω hΩ A kz)).const_mul (𝓕.μ₀ * n * q ^ 2 / m : ℂ)
        |>.const_add (kx ^ 2 + kz ^ 2 : ℂ)
  have hl0 : (kx ^ 2 + kz ^ 2 : ℂ) + 𝓕.μ₀ * n * q ^ 2 / m *
      (2 * b₁ * parallelResonance m Tpar A kz ω 0 +
        -((ω ^ 2 - (A - 1) * kz ^ 2 * (Tpar / m)) / Ω ^ 2) + 0) =
      kx ^ 2 + kz ^ 2 + 𝓕.μ₀ * n * q ^ 2 / m * (2 * (kx ^ 2 * Tperp / (m * Ω ^ 2)) *
        parallelResonance m Tpar (Tperp / Tpar) kz ω 0 -
          (ω ^ 2 - (Tperp / Tpar - 1) * kz ^ 2 * (Tpar / m)) / Ω ^ 2) := by
    rw [hb₁, hA]
    push_cast
    ring
  rw [hl0] at hsum
  refine hsum.congr' (eventually_mem_nhdsWithin.mono fun l (hl : 0 < l) => ?_)
  have hlω : 0 < (l * ω : ℂ).im := by
    rw [im_ofReal_mul]
    exact mul_pos hl hω
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
  dsimp only
  rw [inductiveDispersion, hb, ← hA, tsum_harmonics_eq hm hpar hlω]
  generalize (∑' j : ↥((({0, 1, -1} : Finset ℤ) : Set ℤ)ᶜ), _ : ℂ) = σ
  push_cast
  field_simp

/-!

## D. The growing mode and its threshold

-/

variable {B γ : ℝ}

/-- The long-wavelength limit of the dispersion function at the frequency `i γ`, with the pressures
`n T_⊥` and `n T_∥`. The function `plasmaDispersionImag y` is `1 + i y Z(i y)`. -/
noncomputable def mirrorDispersion (𝓕 : FreeSpace) (m n Tperp Tpar B kx kz γ : ℝ) : ℝ :=
  kz ^ 2 * (1 + (plasmaBeta 𝓕 (n * Tperp) B - plasmaBeta 𝓕 (n * Tpar) B) / 2) +
    kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B *
      (1 - Tperp / Tpar * plasmaDispersionImag (γ / (kz * √(2 * Tpar / m))))) +
    𝓕.μ₀ * (n * m) * γ ^ 2 / B ^ 2

/-- The long-wavelength limit of the dispersion function for a wave that grows without oscillation
in a magnetic field `B`. -/
lemma tendsto_inductiveDispersion_mirror (𝓕 : FreeSpace) (hB : B ≠ 0) (hq : q ≠ 0) (hm : 0 < m)
    (hperp : 0 < Tperp) (hpar : 0 < Tpar) (hγ : 0 < γ) (hkx : kx ≠ 0) (hkz : 0 < kz) (n : ℝ) :
    Tendsto (fun l : ℝ => inductiveDispersion 𝓕 q m n Tperp Tpar (q * B / m) (l * kx) (l * kz)
      (l * (I * γ)) / l ^ 2) (𝓝[>] 0) (𝓝 (mirrorDispersion 𝓕 m n Tperp Tpar B kx kz γ : ℂ)) := by
  have hω : 0 < (I * γ).im := by simpa using hγ
  have hΩ : q * B / m ≠ 0 := div_ne_zero (mul_ne_zero hq hB) hm.ne'
  have h := tendsto_inductiveDispersion 𝓕 hΩ hm hperp hpar hω hkx q n kz
  have ha : 0 < √(2 * Tpar / m) := Real.sqrt_pos.mpr (by positivity)
  have hy : 0 < γ / (kz * √(2 * Tpar / m)) := by positivity
  have hW := ofReal_plasmaDispersionImag hy
  have hR := parallelResonance_eq hm hpar hkz hω (Tperp / Tpar) 0
  have hζ : I * γ / (kz * √(2 * Tpar / m)) = I * (γ / (kz * √(2 * Tpar / m)) : ℝ) := by
    push_cast
    ring
  rw [ofReal_zero, sub_zero, hζ, ← hW] at hR
  have hR' : parallelResonance m Tpar (Tperp / Tpar) kz (I * γ) 0 =
      1 - (Tperp / Tpar : ℝ) * plasmaDispersionImag (γ / (kz * √(2 * Tpar / m))) := by
    rw [hR]
    linear_combination hW
  rw [hR'] at h
  convert h using 2
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB
  have hT' : (Tpar : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpar.ne'
  rw [mirrorDispersion, plasmaBeta, plasmaBeta]
  generalize plasmaDispersionImag (γ / (kz * √(2 * Tpar / m))) = W
  push_cast
  have hI : (I * γ : ℂ) ^ 2 = -(γ : ℂ) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  rw [hI]
  field_simp
  ring

/-- The limit of the dispersion function increases with the growth rate. -/
lemma strictMonoOn_mirrorDispersion (𝓕 : FreeSpace) (hB : B ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hperp : 0 < Tperp) (hpar : 0 < Tpar) (hkz : 0 < kz) (kx : ℝ) :
    StrictMonoOn (mirrorDispersion 𝓕 m n Tperp Tpar B kx kz) (Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have hμ := 𝓕.μ₀_pos
  have hW : plasmaDispersionImag (y / (kz * √(2 * Tpar / m))) ≤
      plasmaDispersionImag (x / (kz * √(2 * Tpar / m))) :=
    antitoneOn_plasmaDispersionImag (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (div_le_div_of_nonneg_right hxy.le (by positivity))
  have hβ : 0 ≤ plasmaBeta 𝓕 (n * Tperp) B := by
    rw [plasmaBeta]
    positivity
  have h1 : 𝓕.μ₀ * (n * m) * x ^ 2 / B ^ 2 < 𝓕.μ₀ * (n * m) * y ^ 2 / B ^ 2 := by
    gcongr
  have h2 : kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar *
      plasmaDispersionImag (x / (kz * √(2 * Tpar / m))))) ≤
        kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar *
          plasmaDispersionImag (y / (kz * √(2 * Tpar / m))))) := by
    gcongr
  simp only [mirrorDispersion]
  linarith

/-- The limit of the dispersion function at vanishing growth rate. -/
lemma mirrorDispersion_zero (𝓕 : FreeSpace) (m n Tperp Tpar B kx kz : ℝ) :
    mirrorDispersion 𝓕 m n Tperp Tpar B kx kz 0 =
      kz ^ 2 * (1 + (plasmaBeta 𝓕 (n * Tperp) B - plasmaBeta 𝓕 (n * Tpar) B) / 2) +
        kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar)) := by
  simp [mirrorDispersion]

/-- The limit of the dispersion function is continuous in the growth rate. -/
lemma continuous_mirrorDispersion (𝓕 : FreeSpace) (m n Tperp Tpar B kx kz : ℝ) :
    Continuous (mirrorDispersion 𝓕 m n Tperp Tpar B kx kz) := by
  unfold mirrorDispersion
  fun_prop

/-- For a given direction of the wavevector there is a mode that grows without oscillation if and
only if the limit of the dispersion function is negative at vanishing growth rate. -/
lemma exists_mirrorDispersion_eq_zero_iff (𝓕 : FreeSpace) (hB : B ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hperp : 0 < Tperp) (hpar : 0 < Tpar) (hkz : 0 < kz) :
    (∃ γ > 0, mirrorDispersion 𝓕 m n Tperp Tpar B kx kz γ = 0) ↔
      kz ^ 2 * (1 + (plasmaBeta 𝓕 (n * Tperp) B - plasmaBeta 𝓕 (n * Tpar) B) / 2) +
        kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar)) < 0 := by
  have hmono := strictMonoOn_mirrorDispersion 𝓕 hB hm hn hperp hpar hkz kx
  rw [← mirrorDispersion_zero 𝓕 m]
  constructor
  · rintro ⟨γ, hγ, h⟩
    have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hγ.le) hγ
    rwa [h] at h1
  · intro h
    set D := mirrorDispersion 𝓕 m n Tperp Tpar B kx kz with hD
    have hμ := 𝓕.μ₀_pos
    set c : ℝ := 𝓕.μ₀ * (n * m) / B ^ 2 with hc
    have hc0 : 0 < c := by positivity
    set y : ℝ := √(-D 0 / c) with hy
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hyc : c * y ^ 2 = -D 0 := by
      rw [hy, Real.sq_sqrt (div_nonneg (by linarith) hc0.le)]
      field_simp
    have hDy : 0 ≤ D y := by
      have hW : plasmaDispersionImag (y / (kz * √(2 * Tpar / m))) ≤ 1 :=
        plasmaDispersionImag_le_one (by positivity)
      have hβ : 0 ≤ plasmaBeta 𝓕 (n * Tperp) B := by
        rw [plasmaBeta]
        positivity
      have h2 : kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar * 1)) ≤
          kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar *
            plasmaDispersionImag (y / (kz * √(2 * Tpar / m))))) := by
        gcongr
      have h3 : 𝓕.μ₀ * (n * m) * y ^ 2 / B ^ 2 = c * y ^ 2 := by rw [hc]; ring
      have h4 := mirrorDispersion_zero 𝓕 m n Tperp Tpar B kx kz
      rw [mul_one] at h2
      have h5 : D y = kz ^ 2 * (1 + (plasmaBeta 𝓕 (n * Tperp) B - plasmaBeta 𝓕 (n * Tpar) B) / 2) +
          kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar *
            plasmaDispersionImag (y / (kz * √(2 * Tpar / m))))) + 𝓕.μ₀ * (n * m) * y ^ 2 / B ^ 2 :=
        rfl
      linarith
    obtain ⟨γ, hγ, h0⟩ := intermediate_value_Icc hy0
      (continuous_mirrorDispersion 𝓕 m n Tperp Tpar B kx kz).continuousOn ⟨h.le, hDy⟩
    refine ⟨γ, lt_of_le_of_ne hγ.1 fun h1 => ?_, h0⟩
    rw [← h1] at h0
    exact h.ne h0

/-- The kinetic threshold of the mirror instability. In a plasma that is stable to the bending of
field lines, `(β_∥ - β_⊥) / 2 ≤ 1`, the dispersion function in the limit of long wavelengths has a
purely growing mode for some direction of the wavevector if and only if `T_⊥ / T_∥ - 1 > 1 / β_⊥`.
-/
lemma kinetic_mirror_threshold (𝓕 : FreeSpace) (hB : B ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hperp : 0 < Tperp) (hpar : 0 < Tpar) (hkx : kx ≠ 0)
    (hbend : (plasmaBeta 𝓕 (n * Tpar) B - plasmaBeta 𝓕 (n * Tperp) B) / 2 ≤ 1) :
    (∃ kz > 0, ∃ γ > 0, mirrorDispersion 𝓕 m n Tperp Tpar B kx kz γ = 0) ↔
      1 / plasmaBeta 𝓕 (n * Tperp) B < Tperp / Tpar - 1 := by
  have hμ := 𝓕.μ₀_pos
  have hβ : 0 < plasmaBeta 𝓕 (n * Tperp) B := by
    rw [plasmaBeta]
    positivity
  set β := plasmaBeta 𝓕 (n * Tperp) B with hβd
  set F : ℝ := 1 + (β - plasmaBeta 𝓕 (n * Tpar) B) / 2 with hF
  have hF0 : 0 ≤ F := by
    rw [hF]
    linarith
  have hkx2 : 0 < kx ^ 2 := by positivity
  rw [div_lt_iff₀ hβ]
  constructor
  · rintro ⟨kz, hkz, h⟩
    have h1 := (exists_mirrorDispersion_eq_zero_iff 𝓕 hB hm hn hperp hpar hkz).mp h
    rw [← hβd, ← hF] at h1
    have h2 : 0 ≤ kz ^ 2 * F := by positivity
    have h3 : kx ^ 2 * (1 + β * (1 - Tperp / Tpar)) < 0 := by linarith
    have h4 := (pos_iff_neg_of_mul_neg h3).mp hkx2
    linarith
  · intro h
    set η : ℝ := (Tperp / Tpar - 1) * β - 1 with hη
    have hη0 : 0 < η := by
      rw [hη]
      linarith
    have hkz : 0 < |kx| * √(η / (F + 1)) :=
      mul_pos (abs_pos.mpr hkx) (Real.sqrt_pos.mpr (by positivity))
    refine ⟨_, hkz, (exists_mirrorDispersion_eq_zero_iff 𝓕 hB hm hn hperp hpar hkz).mpr ?_⟩
    rw [← hβd, ← hF, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    have h1 : η / (F + 1) * F < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h2 : 1 + β * (1 - Tperp / Tpar) = -η := by
      rw [hη]
      ring
    rw [h2]
    nlinarith

/-- If the double-adiabatic equations have a growing mirror mode, then the temperature ratio is
larger than 6 and the kinetic threshold is exceeded. The converse does not hold, since the kinetic
threshold `T_⊥ / T_∥ - 1 > 1 / β_⊥` is exceeded for every ratio `T_⊥ / T_∥ > 1` at large `β_⊥`. -/
lemma kinetic_mirror_of_mirrorFunction_neg (𝓕 : FreeSpace) (hB : B ≠ 0) (hn : 0 < n)
    (hperp : 0 < Tperp) (hpar : 0 < Tpar)
    (h : mirrorFunction 𝓕 (n * Tpar) (n * Tperp) B < 0) :
    6 < Tperp / Tpar ∧ 1 / plasmaBeta 𝓕 (n * Tperp) B < Tperp / Tpar - 1 := by
  have hμ := 𝓕.μ₀_pos
  have hβ : 0 < plasmaBeta 𝓕 (n * Tperp) B := by
    rw [plasmaBeta]
    positivity
  have h1 : mirrorFunction 𝓕 (n * Tpar) (n * Tperp) B =
      1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar / 6) := by
    rw [mirrorFunction, plasmaBeta]
    field_simp
    ring
  rw [h1] at h
  have h6 : 6 < Tperp / Tpar := by
    by_contra hne
    nlinarith [mul_nonneg hβ.le (by linarith : 0 ≤ 1 - Tperp / Tpar / 6)]
  refine ⟨h6, ?_⟩
  rw [div_lt_iff₀ hβ]
  nlinarith

/-!

## E. The growing mode at finite wavelength

-/

/-- The resonance integrals at an imaginary frequency. Complex conjugation changes the sign of the
multiple of the gyrofrequency. -/
private lemma conj_parallelResonance (m T A kz ν γ : ℝ) :
    (starRingEnd ℂ) (parallelResonance m T A kz (I * γ) ν) =
      parallelResonance m T A kz (I * γ) (-ν) := by
  rw [parallelResonance, ← integral_conj, parallelResonance, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h1 : maxwellianLine m T (-u) = maxwellianLine m T u := by simp [maxwellianLine]
  dsimp only
  rw [h1, map_mul, conj_ofReal, map_div₀]
  simp only [map_add, map_sub, map_mul, map_one, map_neg, conj_I, conj_ofReal, ofReal_neg]
  rw [← neg_div_neg_eq]
  congr 2 <;> ring

/-- The dispersion function is real at an imaginary frequency. -/
lemma inductiveDispersion_im_eq_zero (𝓕 : FreeSpace) (q m n Tperp Tpar Ω kx kz γ : ℝ) :
    (inductiveDispersion 𝓕 q m n Tperp Tpar Ω kx kz (I * γ)).im = 0 := by
  rw [← conj_eq_iff_im]
  simp only [inductiveDispersion, map_add, map_mul, map_pow, map_div₀, conj_ofReal, conj_tsum,
    conj_parallelResonance]
  congr 2
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply, besselWeightTransverse_neg, Int.cast_neg, neg_mul, neg_neg]

/-- The dispersion function is continuous in the growth rate. -/
private lemma continuousOn_inductiveDispersion (𝓕 : FreeSpace) (hm : 0 < m) (hpar : 0 < Tpar)
    (q n Tperp Ω kx kz : ℝ) {g₁ : ℝ} (hg₁ : 0 < g₁) (g₂ : ℝ) :
    ContinuousOn (fun γ : ℝ => inductiveDispersion 𝓕 q m n Tperp Tpar Ω kx kz (I * γ))
      (Icc g₁ g₂) := by
  set A := Tperp / Tpar with hA
  set b := kx ^ 2 * Tperp / (m * Ω ^ 2) with hb
  have hbi := (integrable_resonanceBound hm hpar A kz g₂).div_const g₁
  have hbound (ν : ℝ) {γ : ℝ} (hγ : γ ∈ Icc g₁ g₂) (u : ℝ) : ‖(maxwellianLine m Tpar u : ℂ) *
      ((I * γ + (A - 1) * kz * u) / (I * γ - ν - kz * u))‖ ≤
        maxwellianLine m Tpar u * (g₂ + |(A - 1) * kz| * |u|) / g₁ := by
    have hγ0 : 0 < γ := hg₁.trans_le hγ.1
    rw [norm_mul, norm_real, Real.norm_of_nonneg (maxwellianLine_nonneg m Tpar u), norm_div,
      mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (maxwellianLine_nonneg m Tpar u)
    have h := im_le_norm_sub (I * γ) (ν + kz * u)
    rw [ofReal_add, ← sub_sub, ofReal_mul, I_mul_im, ofReal_re] at h
    have h1 := norm_numerator_le (I * γ) A kz u
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hγ0.le] at h1
    have hg₂ : 0 ≤ g₂ := hγ0.le.trans hγ.2
    exact div_le_div₀ (by positivity) (h1.trans (by linarith [hγ.2])) hg₁ (hγ.1.trans h)
  have hterm (ν : ℝ) : ContinuousOn (fun γ : ℝ => parallelResonance m Tpar A kz (I * γ) ν)
      (Icc g₁ g₂) := by
    refine continuousOn_of_dominated (fun γ hγ => ?_)
      (fun γ hγ => Eventually.of_forall fun u => hbound ν hγ u) hbi
      (Eventually.of_forall fun u => ?_)
    · have hω : 0 < (I * γ : ℂ).im := by simpa using hg₁.trans_le hγ.1
      exact ((continuous_ofReal.comp (continuous_maxwellianLine m Tpar)).mul
        (continuous_parallelResonance_integrand hω A kz ν)).aestronglyMeasurable
    · refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun γ hγ => ?_)
      have hω : 0 < (I * γ : ℂ).im := by simpa using hg₁.trans_le hγ.1
      have h := sub_ne_zero_of_im hω (ν + kz * u)
      push_cast at h
      rwa [sub_sub]
  have hsum : ContinuousOn (fun γ : ℝ => ∑' j : ℤ, (besselWeightTransverse b j : ℂ) *
      parallelResonance m Tpar A kz (I * γ) (j * Ω)) (Icc g₁ g₂) := by
    refine continuousOn_tsum (fun j => continuousOn_const.mul (hterm _))
      ((summable_besselWeightTransverse b).norm.mul_right
        (∫ u, maxwellianLine m Tpar u * (g₂ + |(A - 1) * kz| * |u|) / g₁)) fun j γ hγ => ?_
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hbi
      (Eventually.of_forall fun u => hbound _ hγ u)) (norm_nonneg _)
  exact continuousOn_const.add (continuousOn_const.mul hsum)

/-- Above the threshold for a given direction of the wavevector the exact dispersion function, with
all harmonics of the gyrofrequency, has a zero at a frequency `i γ` with `γ > 0` for all
sufficiently small wavevectors `l (k_x, 0, k_z)`. -/
lemma eventually_exists_growing_inductiveMode (𝓕 : FreeSpace) (hB : B ≠ 0) (hq : q ≠ 0) (hm : 0 < m)
    (hn : 0 < n) (hperp : 0 < Tperp) (hpar : 0 < Tpar) (hkx : kx ≠ 0) (hkz : 0 < kz)
    (h : kz ^ 2 * (1 + (plasmaBeta 𝓕 (n * Tperp) B - plasmaBeta 𝓕 (n * Tpar) B) / 2) +
      kx ^ 2 * (1 + plasmaBeta 𝓕 (n * Tperp) B * (1 - Tperp / Tpar)) < 0) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∃ γ : ℝ, 0 < γ ∧ inductiveDispersion 𝓕 q m n Tperp Tpar (q * B / m)
      (l * kx) (l * kz) (I * γ) = 0 := by
  obtain ⟨γ₀, hγ₀, h0⟩ := (exists_mirrorDispersion_eq_zero_iff 𝓕 hB hm hn hperp hpar hkz).mpr h
  have hmono := strictMonoOn_mirrorDispersion 𝓕 hB hm hn hperp hpar hkz kx
  have hneg : mirrorDispersion 𝓕 m n Tperp Tpar B kx kz (γ₀ / 2) < 0 := by
    rw [← h0]
    exact hmono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr hγ₀.le) (by linarith)
  have hpos : 0 < mirrorDispersion 𝓕 m n Tperp Tpar B kx kz (2 * γ₀) := by
    rw [← h0]
    exact hmono (mem_Ici.mpr hγ₀.le) (mem_Ici.mpr (by positivity)) (by linarith)
  have hlim (γ : ℝ) (hγ : 0 < γ) := (continuous_re.tendsto _).comp
    (tendsto_inductiveDispersion_mirror 𝓕 hB hq hm hperp hpar hγ hkx hkz n)
  have e1 := (hlim (γ₀ / 2) (by positivity)).eventually_lt_const
    (show (mirrorDispersion 𝓕 m n Tperp Tpar B kx kz (γ₀ / 2) : ℂ).re < 0 by
      rw [ofReal_re]
      exact hneg)
  have e2 := (hlim (2 * γ₀) (by positivity)).eventually_const_lt
    (show 0 < (mirrorDispersion 𝓕 m n Tperp Tpar B kx kz (2 * γ₀) : ℂ).re by
      rw [ofReal_re]
      exact hpos)
  filter_upwards [e1, e2, self_mem_nhdsWithin] with l h1 h2 (hl : 0 < l)
  have hre (z : ℂ) : (z / (l : ℂ) ^ 2).re = z.re / l ^ 2 := by
    rw [← ofReal_pow, div_ofReal_re]
  have harg (γ : ℝ) : (l * (I * γ) : ℂ) = I * ((l * γ : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [Function.comp_apply, hre, harg] at h1 h2
  have hl2 : 0 < l ^ 2 := by positivity
  have h1' := neg_of_div_neg_left h1 hl2.le
  have h2' := (div_pos_iff_of_pos_right hl2).mp h2
  have hc := continuous_re.comp_continuousOn (continuousOn_inductiveDispersion 𝓕 hm hpar q n Tperp
    (q * B / m) (l * kx) (l * kz) (by positivity : 0 < l * (γ₀ / 2)) (l * (2 * γ₀)))
  obtain ⟨γ, hγ, hz⟩ := intermediate_value_Icc
    (mul_le_mul_of_nonneg_left (by linarith) hl.le) hc ⟨h1'.le, h2'.le⟩
  refine ⟨γ, (by positivity : 0 < l * (γ₀ / 2)).trans_le hγ.1, Complex.ext hz ?_⟩
  rw [zero_im]
  exact inductiveDispersion_im_eq_zero 𝓕 q m n Tperp Tpar _ _ _ γ

end Plasma
