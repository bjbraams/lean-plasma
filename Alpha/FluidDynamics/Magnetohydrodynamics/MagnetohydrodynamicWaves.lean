/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.ForceOperator
public import Mathlib.Analysis.Complex.Basic
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# Waves in an ideal conducting fluid

The Alfvén wave and the slow and fast magnetosonic waves.

## i. Overview

A uniform ideal fluid of density `ρ` and pressure `p` at rest in a uniform magnetic field `B` along
the third axis carries three kinds of waves. The perturbations vary as `exp (i (k ⬝ x - ω t))`, with
the wavevector `(kx, 0, kz)`. With the sound speed `a² = γ p / ρ` and the Alfvén speed `v_A² = B² /
(μ₀ ρ)`, the shear wave has `ω² = kz² v_A²`. The slow and fast compressive waves satisfy `ω⁴ - k²
(a² + v_A²) ω² + k² kz² a² v_A² = 0`.

Let `h` be the square of the phase speed of the shear wave. The squares of the phase speeds of the
compressive waves are real and lie on either side of `h`.

The equations for the amplitudes are linked to the force operator of a uniform equilibrium. The
standing wave `cos (ω t) cos (k ⬝ x) a` satisfies the linearized equation of motion if and only if
`a` is the velocity amplitude of a mode with the frequency `ω`.

There are also modes of zero frequency. The entropy mode is a perturbation of the density alone. For
a wavevector perpendicular to the field every perturbation without motion along the wavevector has
zero frequency if the total pressure is not perturbed.

## ii. Key results

- `FluidDynamics.IsIdealMHDMode` : The linearized equations for the amplitudes.
- `FluidDynamics.exists_idealMHDMode_iff` : The dispersion relation.
- `FluidDynamics.slowSpeedSq_le`, `FluidDynamics.le_fastSpeedSq` : The order of the phase speeds.
- `FluidDynamics.isIdealMHDMode_zero_iff` : The modes of zero frequency for perpendicular
  propagation.
- `FluidDynamics.forceOperator_planeDisplacement` : The force operator on a plane wave, for any
  direction of the uniform field and of the wavevector.
- `FluidDynamics.standingWave_iff` : Modes are solutions of the linearized equation of motion.

## iii. Table of contents

- A. The linearized equations
- B. The dispersion relation
- C. The order of the phase speeds
- D. Modes of zero frequency
- E. The force operator on plane waves

## iv. References

* J. P. Freidberg, Ideal MHD, on waves in a homogeneous plasma. [ref: freidberg_2014]
* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on waves in a homogeneous plasma. [ref: goedbloed_keppens_poedts_2019]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023, pages 25 and 26, for the
  Alfvén speed in SI units and the sound speed of a perfect gas. [ref: beresnyak_2023]
-/

@[expose] public section

namespace FluidDynamics

open Electromagnetism

/-!

## A. The linearized equations

-/

/-- The square `γ p / ρ` of the sound speed. -/
noncomputable def soundSpeedSq (γ p ρ : ℝ) : ℝ := γ * p / ρ

/-- The square `B² / (μ₀ ρ)` of the Alfvén speed. -/
noncomputable def alfvenSpeedSq (𝓕 : FreeSpace) (B ρ : ℝ) : ℝ := B ^ 2 / (𝓕.μ₀ * ρ)

/-- The amplitudes `ρ₁` of the density, `p₁` of the pressure, `v` of the velocity and `b` of the
magnetic field satisfy the linearized equations of an ideal conducting fluid, with the magnetic
field `B` along the third axis and the wavevector `(kx, 0, kz)`. -/
structure IsIdealMHDMode (𝓕 : FreeSpace) (γ p ρ B kx kz : ℝ) (ω ρ₁ p₁ : ℂ) (v b : Fin 3 → ℂ) :
    Prop where
  /-- The continuity equation. -/
  mass : ω * ρ₁ = ρ * (kx * v 0 + kz * v 2)
  /-- The first component of the momentum equation. -/
  momentum_zero : ω * ρ * v 0 = kx * p₁ + (kx * B * b 2 - kz * B * b 0) / 𝓕.μ₀
  /-- The second component of the momentum equation. -/
  momentum_one : ω * ρ * v 1 = -(kz * B * b 1) / 𝓕.μ₀
  /-- The third component of the momentum equation. -/
  momentum_two : ω * ρ * v 2 = kz * p₁
  /-- The adiabatic equation for the pressure. -/
  energy : ω * p₁ = γ * p * (kx * v 0 + kz * v 2)
  /-- The first component of the induction equation. -/
  induction_zero : ω * b 0 = -(kz * B * v 0)
  /-- The second component of the induction equation. -/
  induction_one : ω * b 1 = -(kz * B * v 1)
  /-- The third component of the induction equation. -/
  induction_two : ω * b 2 = kx * B * v 0
  /-- The magnetic field has no divergence. -/
  divergence : kx * b 0 + kz * b 2 = 0

/-!

## B. The dispersion relation

-/

variable {𝓕 : FreeSpace} {γ p ρ B kx kz : ℝ} {ω ρ₁ p₁ : ℂ} {v b : Fin 3 → ℂ}

/-- The equations for the velocity alone, for a mode of nonzero frequency. The component
perpendicular to the wavevector and the field is independent of the other two. -/
lemma IsIdealMHDMode.velocity_equations (h : IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ v b)
    (hρ : ρ ≠ 0) :
    ω ^ 2 * v 1 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * v 1 ∧
      ω ^ 2 * v 0 = kx * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2) +
        (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * v 0 ∧
      ω ^ 2 * v 2 = kz * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  have h0 := h.momentum_zero
  have h1 := h.momentum_one
  have h2 := h.momentum_two
  rw [add_div' _ _ _ hμ, eq_div_iff hμ] at h0
  rw [eq_div_iff hμ] at h1
  simp only [alfvenSpeedSq, soundSpeedSq]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination ω * h1 - kz * B * h.induction_one
  · linear_combination ω * h0 + kx * 𝓕.μ₀ * h.energy + kx * B * h.induction_two -
      kz * B * h.induction_zero
  · linear_combination ω * h2 + kz * h.energy

/-- A velocity that satisfies the velocity equations at a nonzero frequency belongs to a mode. -/
lemma exists_idealMHDMode_of_velocity (hρ : ρ ≠ 0) (hω : ω ≠ 0)
    (h1 : ω ^ 2 * v 1 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * v 1)
    (h0 : ω ^ 2 * v 0 = kx * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2) +
      (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * v 0)
    (h2 : ω ^ 2 * v 2 = kz * soundSpeedSq γ p ρ * (kx * v 0 + kz * v 2)) :
    ∃ ρ₁ p₁ b, IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ v b := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hμ : (𝓕.μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr 𝓕.μ₀_ne_zero
  simp only [alfvenSpeedSq, soundSpeedSq] at h0 h1 h2
  push_cast at h0 h1 h2
  field_simp at h0 h1 h2
  refine ⟨ρ * (kx * v 0 + kz * v 2) / ω, γ * p * (kx * v 0 + kz * v 2) / ω,
    ![-(kz * B * v 0) / ω, -(kz * B * v 1) / ω, kx * B * v 0 / ω],
      ⟨by field_simp, ?_, ?_, by field_simp; linear_combination h2, by field_simp, ?_, ?_, ?_,
        ?_⟩⟩ <;>
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> field_simp
  · linear_combination h0
  · linear_combination h1
  · ring

/-- The dispersion relation of an ideal conducting fluid. For a nonzero frequency there is a mode
with a nonzero velocity if and only if the frequency is that of the shear wave or satisfies the
relation for the compressive waves. -/
lemma exists_idealMHDMode_iff (hρ : ρ ≠ 0) (hω : ω ≠ 0) :
    (∃ ρ₁ p₁ v b, v ≠ 0 ∧ IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ v b) ↔
      ω ^ 2 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ ∨
        (ω ^ 2) ^ 2 - (kx ^ 2 + kz ^ 2) * (soundSpeedSq γ p ρ + alfvenSpeedSq 𝓕 B ρ) * ω ^ 2 +
          (kx ^ 2 + kz ^ 2) * kz ^ 2 * soundSpeedSq γ p ρ * alfvenSpeedSq 𝓕 B ρ = 0 := by
  constructor
  · rintro ⟨ρ₁, p₁, v, b, hv, h⟩
    obtain ⟨h1, h0, h2⟩ := h.velocity_equations hρ
    generalize (soundSpeedSq γ p ρ : ℂ) = a at *
    generalize (alfvenSpeedSq 𝓕 B ρ : ℂ) = c at *
    by_contra hne
    obtain ⟨hne1, hne2⟩ := not_or.mp hne
    refine hv (funext fun i => ?_)
    have hv1 : v 1 = 0 := by
      by_contra h'
      exact hne1 (mul_right_cancel₀ h' h1)
    have hv0 : v 0 = 0 := by
      by_contra h'
      refine hne2 (mul_right_cancel₀ h' ?_)
      linear_combination (ω ^ 2 - kz ^ 2 * a) * h0 + kx * kz * a * h2
    have hv2 : v 2 = 0 := by
      by_contra h'
      refine hne2 (mul_right_cancel₀ h' ?_)
      linear_combination (ω ^ 2 - kx ^ 2 * a - (kx ^ 2 + kz ^ 2) * c) * h2 + kx * kz * a * h0
    fin_cases i <;> assumption
  · rintro (h | h)
    · obtain ⟨ρ₁, p₁, b, hm⟩ := exists_idealMHDMode_of_velocity (𝓕 := 𝓕) (γ := γ) (p := p)
        (B := B) (kx := kx) (kz := kz) (v := ![0, 1, 0]) hρ hω (by simp [h]) (by simp) (by simp)
      exact ⟨ρ₁, p₁, _, b, fun h' => one_ne_zero (congrFun h' 1), hm⟩
    · by_cases hz : ω ^ 2 - kz ^ 2 * soundSpeedSq γ p ρ = 0 ∧ (kx * kz * soundSpeedSq γ p ρ : ℂ) = 0
      · obtain ⟨ρ₁, p₁, b, hm⟩ := exists_idealMHDMode_of_velocity (𝓕 := 𝓕) (γ := γ) (p := p)
          (B := B) (kx := kx) (kz := kz) (v := ![0, 0, 1]) hρ hω (by simp)
          (by have h' := hz.2; simp at h' ⊢; tauto) (by simp; linear_combination hz.1)
        exact ⟨ρ₁, p₁, _, b, fun h' => one_ne_zero (congrFun h' 2), hm⟩
      · obtain ⟨ρ₁, p₁, b, hm⟩ := exists_idealMHDMode_of_velocity (𝓕 := 𝓕) (γ := γ) (p := p)
          (B := B) (kx := kx) (kz := kz)
          (v := ![ω ^ 2 - kz ^ 2 * soundSpeedSq γ p ρ, 0, kx * kz * soundSpeedSq γ p ρ]) hρ hω
          (by simp) (by simp; linear_combination h) (by simp; ring)
        exact ⟨ρ₁, p₁, _, b, fun h' => hz ⟨congrFun h' 0, congrFun h' 2⟩, hm⟩

/-!

## C. The order of the phase speeds

-/

section

variable {a c h : ℝ}

/-- The square of the phase speed of the slow wave, where `a` and `c` are the squares of the sound
speed and the Alfvén speed and `h` is the square of the phase speed of the shear wave. -/
noncomputable def slowSpeedSq (a c h : ℝ) : ℝ := (a + c - √((a + c) ^ 2 - 4 * a * h)) / 2

/-- The square of the phase speed of the fast wave, where `a` and `c` are the squares of the sound
speed and the Alfvén speed and `h` is the square of the phase speed of the shear wave. -/
noncomputable def fastSpeedSq (a c h : ℝ) : ℝ := (a + c + √((a + c) ^ 2 - 4 * a * h)) / 2

/-- The discriminant `(a + c)² - 4 a h` in the equation for the slow and fast speeds is not negative
for `h ≤ c` and `a ≥ 0`. -/
private lemma speed_discriminant_nonneg (ha : 0 ≤ a) (hc : h ≤ c) :
    0 ≤ (a + c) ^ 2 - 4 * a * h := by
  nlinarith [sq_nonneg (a - c), mul_nonneg ha (sub_nonneg.mpr hc)]

/-- The slow and fast speeds are the solutions of the relation for the compressive waves. -/
lemma compressive_iff (ha : 0 ≤ a) (hc : h ≤ c) (x : ℝ) :
    x ^ 2 - (a + c) * x + a * h = 0 ↔ x = slowSpeedSq a c h ∨ x = fastSpeedSq a c h := by
  have hs := Real.sq_sqrt (speed_discriminant_nonneg ha hc)
  have hf : x ^ 2 - (a + c) * x + a * h =
      (x - slowSpeedSq a c h) * (x - fastSpeedSq a c h) := by
    rw [slowSpeedSq, fastSpeedSq]
    linear_combination hs / 4
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The squared phase speed of the slow wave is not negative. -/
lemma slowSpeedSq_nonneg (ha : 0 ≤ a) (hh : 0 ≤ h) (hc : h ≤ c) : 0 ≤ slowSpeedSq a c h := by
  have hs : √((a + c) ^ 2 - 4 * a * h) ≤ a + c :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg ha hh]⟩
  rw [slowSpeedSq]
  linarith

/-- The distance of `2 h` from `a + c` is at most the square root in the phase speeds. -/
private lemma abs_two_mul_sub_le (hh : 0 ≤ h) (hc : h ≤ c) :
    |2 * h - (a + c)| ≤ √((a + c) ^ 2 - 4 * a * h) :=
  Real.abs_le_sqrt (by nlinarith [mul_nonneg hh (sub_nonneg.mpr hc)])

/-- The slow wave is not faster than the shear wave. -/
lemma slowSpeedSq_le (hh : 0 ≤ h) (hc : h ≤ c) : slowSpeedSq a c h ≤ h := by
  have := (abs_le.mp (abs_two_mul_sub_le (a := a) hh hc)).1
  rw [slowSpeedSq]
  linarith

/-- The fast wave is not slower than the shear wave. -/
lemma le_fastSpeedSq (hh : 0 ≤ h) (hc : h ≤ c) : h ≤ fastSpeedSq a c h := by
  have := (abs_le.mp (abs_two_mul_sub_le (a := a) hh hc)).2
  rw [fastSpeedSq]
  linarith

/-- The shear wave has the same phase speed as one of the compressive waves exactly if `h = 0`, for
propagation perpendicular to the field, or `h = c`, for propagation along the field. -/
lemma shear_eq_compressive_iff (ha : 0 ≤ a) (hc : h ≤ c) :
    h = slowSpeedSq a c h ∨ h = fastSpeedSq a c h ↔ h = 0 ∨ h = c := by
  rw [← compressive_iff ha hc, show h ^ 2 - (a + c) * h + a * h = h * (h - c) by ring, mul_eq_zero,
    sub_eq_zero]

end

/-!

## D. Modes of zero frequency

-/

/-- The entropy mode. A perturbation of the density alone is a mode of zero frequency. -/
lemma isIdealMHDMode_entropy (ρ₁ : ℂ) : IsIdealMHDMode 𝓕 γ p ρ B kx kz 0 ρ₁ 0 0 0 := by
  constructor <;> simp

/-- For a wavevector perpendicular to the magnetic field the modes of zero frequency are the
perturbations without motion along the wavevector, without a magnetic field along the wavevector
and without a perturbation of the total pressure. -/
lemma isIdealMHDMode_zero_iff (hρ : ρ ≠ 0) (hkx : kx ≠ 0) :
    IsIdealMHDMode 𝓕 γ p ρ B kx 0 0 ρ₁ p₁ v b ↔ v 0 = 0 ∧ b 0 = 0 ∧ p₁ + B * b 2 / 𝓕.μ₀ = 0 := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hk' : (kx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkx
  constructor
  · intro h
    have h1 := h.mass
    have h2 := h.divergence
    have h3 := h.momentum_zero
    simp only [zero_mul, Complex.ofReal_zero, add_zero, sub_zero, zero_eq_mul, mul_eq_zero, hρ',
      hk', false_or] at h1 h2 h3
    refine ⟨h1, h2, mul_left_cancel₀ hk' ?_⟩
    linear_combination -h3
  · rintro ⟨h1, h2, h3⟩
    constructor <;> simp only [zero_mul, Complex.ofReal_zero, h1, h2, mul_zero, add_zero, neg_zero,
      zero_div, sub_zero]
    linear_combination -kx * h3

/-!

## E. The force operator on plane waves

-/

open InnerProductSpace Matrix Space Time

/-- The phase `k ⬝ x` of a plane wave with the wavevector `k`. -/
noncomputable def planePhase (k : EuclideanSpace ℝ (Fin 3)) (x : Space) : ℝ := ∑ i, k i * x i

/-- The displacement `cos (k ⬝ x) a`. -/
noncomputable def planeDisplacement (k a : EuclideanSpace ℝ (Fin 3)) (x : Space) :
    EuclideanSpace ℝ (Fin 3) := Real.cos (planePhase k x) • a

/-- The restoring force `(k ⨯ (k ⨯ (a ⨯ B))) ⨯ B / μ₀ + γ p (k ⬝ a) k` for a plane wave with the
wavevector `k` and the amplitude `a` in a uniform fluid with the pressure `p` and the field `B`. -/
noncomputable def planeWaveForce (𝓕 : FreeSpace) (γ p : ℝ) (B k a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  𝓕.μ₀⁻¹ • ((k ⨯ₑ₃ (k ⨯ₑ₃ (a ⨯ₑ₃ B))) ⨯ₑ₃ B) + (γ * p * ⟪k, a⟫_ℝ) • k

/-- The phase of a plane wave has the gradient `k`. -/
private lemma hasFDerivAt_planePhase (k : EuclideanSpace ℝ (Fin 3)) (x : Space) :
    HasFDerivAt (planePhase k) (∑ i, k i • fderiv ℝ (fun x : Space => x i) x) x :=
  HasFDerivAt.fun_sum fun i _ =>
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x i) x).hasFDerivAt.const_mul (k i)

/-- The gradient of a function of the phase of a plane wave. -/
private lemma grad_comp_planePhase {g : ℝ → ℝ} {g' : ℝ} {k : EuclideanSpace ℝ (Fin 3)} {x : Space}
    (hg : HasDerivAt g g' (planePhase k x)) : ∇ (fun x => g (planePhase k x)) x = g' • k := by
  have h (i j : Fin 3) : fderiv ℝ (fun x : Space => x i) x (Space.basis j) =
      if j = i then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
  have h1 : HasFDerivAt (fun x => g (planePhase k x)) _ x :=
    hg.comp_hasFDerivAt x (hasFDerivAt_planePhase k x)
  ext j
  rw [grad_apply, Space.deriv_eq, h1.fderiv]
  simp [h]

/-- The curl of a constant vector times a function of the phase of a plane wave. -/
private lemma curl_comp_planePhase {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (k c : EuclideanSpace ℝ (Fin 3)) :
    (∇ ⨯ fun x => g (planePhase k x) • c) = fun x => g' (planePhase k x) • (k ⨯ₑ₃ c) := by
  funext x
  have hd : Differentiable ℝ fun x => g (planePhase k x) := fun x =>
    ((hg _).comp_hasFDerivAt x (hasFDerivAt_planePhase k x)).differentiableAt
  rw [curl_fun_smul hd (differentiable_const c), grad_comp_planePhase (hg _), curl_const,
    Pi.zero_apply, smul_zero, zero_add, cross_smul_left]

/-- The force operator of a uniform equilibrium multiplies a plane wave by the restoring force. -/
lemma forceOperator_planeDisplacement (𝓕 : FreeSpace) (γ p : ℝ) (B k a : EuclideanSpace ℝ (Fin 3))
    (x : Space) : forceOperator 𝓕 γ (fun _ => B) 0 (fun _ => p) (planeDisplacement k a) x =
      -(Real.cos (planePhase k x) • planeWaveForce 𝓕 γ p B k a) := by
  have hsin (s : ℝ) : HasDerivAt (fun s => -Real.sin s) (-Real.cos s) s :=
    (Real.hasDerivAt_sin s).fun_neg
  have hB₁ : displacementField (fun _ => B) (planeDisplacement k a) =
      fun x => -Real.sin (planePhase k x) • (k ⨯ₑ₃ (a ⨯ₑ₃ B)) := by
    simp only [displacementField, planeDisplacement, cross_smul_left]
    exact curl_comp_planePhase Real.hasDerivAt_cos k _
  have hp₁ : displacementPressure γ (fun _ => p) (planeDisplacement k a) =
      fun x => γ * p * ⟪k, a⟫_ℝ * Real.sin (planePhase k x) := by
    funext x
    have hd : Differentiable ℝ fun x => Real.cos (planePhase k x) := fun x =>
      ((Real.hasDerivAt_cos _).comp_hasFDerivAt x (hasFDerivAt_planePhase k x)).differentiableAt
    have h1 : (∇ ⬝ planeDisplacement k a) x = -Real.sin (planePhase k x) * ⟪k, a⟫_ℝ := by
      have h2 := div_fun_smul (fun x => Real.cos (planePhase k x)) (fun _ => a) hd
        (differentiable_const a) x
      have h3 : (∇ ⬝ fun _ : Space => a) x = 0 := by simp [Space.div, Space.deriv_eq]
      rw [h3, mul_zero, add_zero, grad_comp_planePhase (Real.hasDerivAt_cos _),
        real_inner_smul_left] at h2
      exact h2
    have h4 : ∇ (fun _ : Space => p) x = 0 := by
      ext j
      simp
    rw [displacementPressure, h1, h4, inner_zero_right]
    ring
  have hgrad := grad_comp_planePhase (k := k) (x := x)
    ((Real.hasDerivAt_sin (planePhase k x)).const_mul (γ * p * ⟪k, a⟫_ℝ))
  rw [forceOperator, linearizedForce, hB₁, hp₁, hgrad, curl_comp_planePhase hsin, Pi.zero_apply,
    planeWaveForce]
  have hz (v : EuclideanSpace ℝ (Fin 3)) : (0 : EuclideanSpace ℝ (Fin 3)) ⨯ₑ₃ v = 0 := by simp
  rw [hz, add_zero, cross_smul_left]
  module

/-- The restoring force for the field `B` along the third axis and the wavevector `(kx, 0, kz)`. -/
private lemma planeWaveForce_eq (hρ : ρ ≠ 0) (a : EuclideanSpace ℝ (Fin 3)) :
    planeWaveForce 𝓕 γ p !₂[0, 0, B] !₂[kx, 0, kz] a = ρ •
      !₂[kx * soundSpeedSq γ p ρ * (kx * a 0 + kz * a 2) +
          (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * a 0,
        kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * a 1,
        kz * soundSpeedSq γ p ρ * (kx * a 0 + kz * a 2)] := by
  have hμ := 𝓕.μ₀_ne_zero
  refine ext_three ?_ ?_ ?_ <;>
  simp only [planeWaveForce, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_apply_zero,
    cross_apply_one, cross_apply_two, inner_eq_three, soundSpeedSq, alfvenSpeedSq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
  field_simp <;> ring

/-- The standing wave `cos (ω t) cos (k ⬝ x) a` satisfies the linearized equation of motion
`ρ ∂²ξ/∂t² = F ξ` of a uniform fluid if and only if `a` is the velocity amplitude of a mode with the
frequency `ω`. The magnetic field is along the third axis and the wavevector is `(kx, 0, kz)`. -/
lemma standingWave_iff (hρ : ρ ≠ 0) {ω : ℝ} (hω : ω ≠ 0) (a : EuclideanSpace ℝ (Fin 3)) :
    (∀ (t : Time) (x : Space),
      ρ • ∂ₜ (fun t => ∂ₜ (fun t : Time =>
        Real.cos (ω * t.val) • planeDisplacement !₂[kx, 0, kz] a x) t) t =
      forceOperator 𝓕 γ (fun _ => !₂[0, 0, B]) 0 (fun _ => p)
        (planeDisplacement !₂[kx, 0, kz] (Real.cos (ω * t.val) • a)) x) ↔
      ∃ ρ₁ p₁ b, IsIdealMHDMode 𝓕 γ p ρ B kx kz ω ρ₁ p₁ (fun i => (a i : ℂ)) b := by
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hin (s : ℝ) : HasDerivAt (fun s => ω * s) ω s := by simpa using (hasDerivAt_id s).const_mul ω
  have hd1 (c : EuclideanSpace ℝ (Fin 3)) (t : Time) :
      ∂ₜ (fun t : Time => Real.cos (ω * t.val) • c) t = (-Real.sin (ω * t.val) * ω) • c :=
    Time.deriv_comp_val ((hin _).cos.smul_const c)
  have hd2 (c : EuclideanSpace ℝ (Fin 3)) (t : Time) :
      ∂ₜ (fun t : Time => (-Real.sin (ω * t.val) * ω) • c) t =
        (-(Real.cos (ω * t.val) * ω) * ω) • c :=
    Time.deriv_comp_val (((hin _).sin.fun_neg.mul_const ω).smul_const c)
  have hlin (c : ℝ) : planeWaveForce 𝓕 γ p !₂[0, 0, B] !₂[kx, 0, kz] (c • a) =
      c • planeWaveForce 𝓕 γ p !₂[0, 0, B] !₂[kx, 0, kz] a := by
    simp only [planeWaveForce, cross_smul_left, cross_smul_right, inner_smul_right]
    module
  -- The equation of motion is an equation for the amplitude.
  have key : (∀ (t : Time) (x : Space),
      ρ • ∂ₜ (fun t => ∂ₜ (fun t : Time =>
        Real.cos (ω * t.val) • planeDisplacement !₂[kx, 0, kz] a x) t) t =
      forceOperator 𝓕 γ (fun _ => !₂[0, 0, B]) 0 (fun _ => p)
        (planeDisplacement !₂[kx, 0, kz] (Real.cos (ω * t.val) • a)) x) ↔
      (ρ * ω ^ 2) • a = planeWaveForce 𝓕 γ p !₂[0, 0, B] !₂[kx, 0, kz] a := by
    simp only [hd1, hd2, forceOperator_planeDisplacement, hlin, planeDisplacement]
    constructor
    · intro h
      have h1 := h 0 0
      simp only [planePhase, Space.zero_apply, Time.zero_val, mul_zero, Finset.sum_const_zero,
        Real.cos_zero, one_smul, one_mul] at h1
      rw [← neg_inj, ← h1]
      module
    · intro h t x
      rw [← h]
      module
  rw [key, planeWaveForce_eq hρ, mul_smul, (smul_right_injective _ hρ).eq_iff]
  have hcast : ω ^ 2 • a = !₂[kx * soundSpeedSq γ p ρ * (kx * a 0 + kz * a 2) +
          (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * a 0,
        kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * a 1, kz * soundSpeedSq γ p ρ * (kx * a 0 + kz * a 2)] ↔
      ω ^ 2 * a 0 = kx * soundSpeedSq γ p ρ * (kx * a 0 + kz * a 2) +
          (kx ^ 2 + kz ^ 2) * alfvenSpeedSq 𝓕 B ρ * a 0 ∧
        ω ^ 2 * a 1 = kz ^ 2 * alfvenSpeedSq 𝓕 B ρ * a 1 ∧
          ω ^ 2 * a 2 = kz * soundSpeedSq γ p ρ * (kx * a 0 + kz * a 2) :=
    ⟨fun h => ⟨by simpa using congrArg (fun v => v 0) h, by simpa using congrArg (fun v => v 1) h,
      by simpa using congrArg (fun v => v 2) h⟩, fun ⟨h0, h1, h2⟩ =>
        ext_three (by simpa using h0) (by simpa using h1) (by simpa using h2)⟩
  rw [hcast]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact exists_idealMHDMode_of_velocity hρ hω' (by exact_mod_cast h1) (by exact_mod_cast h0)
      (by exact_mod_cast h2)
  · rintro ⟨ρ₁, p₁, b, h⟩
    obtain ⟨h1, h0, h2⟩ := h.velocity_equations hρ
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

end FluidDynamics
