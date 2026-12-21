/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.Basic
import Alpha.ClassicalMechanics.ChargedParticle.CanonicalMomentum
import Alpha.ClassicalMechanics.ChargedParticle.UniformMagneticField
import Alpha.SpaceAndTime.Time.Derivatives
import Alpha.SpaceAndTime.TimeAndSpace.FixedTime
import Alpha.SpaceAndTime.Space.Derivatives.Curl
/-!

# Alfvén waves of any amplitude

Waves that travel along a uniform field are exact solutions at any amplitude.

## i. Overview

In an ideal fluid with the uniform density `ρ` and a velocity without divergence, the velocity `u`
and the magnetic field `B` combine into the two Elsässer fields `z± = u ± B / √(μ₀ ρ)`. They satisfy
`∂z±/∂t + (z∓ ⬝ ∇) z± = -∇(p + B² / (2 μ₀)) / ρ`. Each field is carried by the other one, and the
two fields interact only where both vary.

If one of the two fields is a constant `c` and the total pressure `p + B² / (2 μ₀)` is constant, the
other field moves with the velocity `c` without change of form. The disturbance may have any
amplitude and any shape, provided that the magnetic field has no divergence. With a uniform field
`B₀` far from the disturbance and the fluid at rest there, `c` is the Alfvén velocity
`∓B₀ / √(μ₀ ρ)`, and the disturbance moves along the field lines.

The pressure in such a wave differs from place to place unless the strength of the magnetic field is
uniform. The wave is a solution for an incompressible fluid, in which the pressure is determined by
the motion. If the strength of the magnetic field is uniform, it is also an exact solution for an
ideal gas.

## ii. Key results

- `FluidDynamics.IsIncompressibleMHD` : The equations for an incompressible ideal fluid.
- `FluidDynamics.elsasserField` : The Elsässer fields.
- `FluidDynamics.IsIncompressibleMHD.elsasser_equation` : The equations for the Elsässer fields.
- `FluidDynamics.isIncompressibleMHD_alfvenWave` : The travelling wave of any amplitude.
- `FluidDynamics.elsasserField_alfvenWave` : One of the Elsässer fields of the wave is constant.
- `FluidDynamics.isIdealMHD_alfvenWave` : The wave in an ideal gas.

## iii. Table of contents

- A. The equations
- B. The Elsässer fields
- C. Travelling fields
- D. Travelling waves

## iv. References

* W. M. Elsasser, The hydromagnetic equations. [ref: elsasser_1950]
* D. Biskamp, Magnetohydrodynamic Turbulence. [ref: biskamp_2003]
-/

@[expose] public section

namespace FluidDynamics

open Plasma

open TimeAndSpace

open ClassicalMechanics ClassicalMechanics.ChargedParticle

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The equations

-/

/-- The equations of ideal magnetohydrodynamics for a fluid with the uniform mass density `ρ` and a
velocity without divergence. -/
structure IsIncompressibleMHD (𝓕 : FreeSpace) (ρ : ℝ) (p : Time → Space → ℝ)
    (u : Time → Space → EuclideanSpace ℝ (Fin 3)) (E : ElectricField) (B : MagneticField)
    (J : CurrentDensity) : Prop where
  /-- Faraday's law and Ampère's law without the displacement current. -/
  lowFrequency : IsLowFrequencyEvolution 𝓕 E B J
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0
  /-- The velocity has no divergence. -/
  div_velocity : ∀ t x, (∇ ⬝ u t) x = 0
  /-- The equation of motion `ρ Du_i/Dt = (J ⨯ B)_i - ∂p/∂x_i`, with the material derivative of
  the flow with the density `ρ` and the velocity `u`. -/
  momentum : ∀ t x i,
    ρ * FluidFlow.materialDerivative 3 ⟨fun _ _ => ρ, u⟩ (fun t x => u t x i) t x =
      (J t x ⨯ₑ₃ B t x) i - ∂[i] (p t) x
  /-- The electric field vanishes in the frame of the fluid. -/
  ohm : ∀ t x, E t x + u t x ⨯ₑ₃ B t x = 0
  /-- The pressure is differentiable in time and space. -/
  differentiable_pressure : Differentiable ℝ ↿p
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿u

/-- The magnetic force is the sum of the tension and minus the gradient of the magnetic
pressure. -/
private lemma lorentz_eq {𝓕 : FreeSpace} {B J : Space → EuclideanSpace ℝ (Fin 3)}
    (hB : Differentiable ℝ B) {x : Space} (hJ : (∇ ⨯ B) x = 𝓕.μ₀ • J x) (i : Fin 3) :
    𝓕.μ₀ * (J x ⨯ₑ₃ B x) i =
      ∑ j, B x j * ∂[j] (fun x => B x i) x - ∂[i] (fun x => ⟪B x, B x⟫_ℝ / 2) x := by
  rw [← curl_cross_self_apply (hB x), hJ, cross_smul_left, PiLp.smul_apply, smul_eq_mul]

/-!

## B. The Elsässer fields

-/

/-- The field `u + σ B / √(μ₀ ρ)`. The two Elsässer fields have `σ = 1` and `σ = -1`. -/
noncomputable def elsasserField (𝓕 : FreeSpace) (ρ σ : ℝ) (u B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := u + (σ / √(𝓕.μ₀ * ρ)) • B

variable {𝓕 : FreeSpace} {ρ σ : ℝ} {p : Time → Space → ℝ}
  {u : Time → Space → EuclideanSpace ℝ (Fin 3)} {E : ElectricField} {B : MagneticField}
  {J : CurrentDensity}

/-- The time derivative of a linear combination `f + a g` of two scalar functions. -/
private lemma time_deriv_add_const_mul {f g : Time → ℝ} {t : Time} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (a : ℝ) :
    ∂ₜ (fun t => f t + a * g t) t = ∂ₜ f t + a * ∂ₜ g t := by
  simp only [Time.deriv_eq]
  rw [fderiv_fun_add hf (hg.const_mul _), fderiv_const_mul hg]
  rfl

/-- The space derivative of a linear combination `f + a g` of two scalar functions. -/
private lemma deriv_add_const_mul {f g : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a : ℝ) (j : Fin 3) :
    ∂[j] (fun x => f x + a * g x) x = ∂[j] f x + a * ∂[j] g x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_add hf (hg.const_mul _), fderiv_const_mul hg]
  rfl

/-- The magnetic pressure is differentiable. -/
private lemma differentiableAt_inner_self_div_two {B : Space → EuclideanSpace ℝ (Fin 3)}
    {x : Space} (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun x => ⟪B x, B x⟫_ℝ / 2) x := by
  simp only [div_eq_inv_mul]
  exact (hB.inner ℝ hB).const_mul _

/-- Each Elsässer field is carried by the other one: the material derivative of `z±` along the flow
with the velocity `z∓` is minus the gradient of the total pressure `p + B² / (2 μ₀)` divided by the
density. -/
lemma IsIncompressibleMHD.elsasser_equation (h : IsIncompressibleMHD 𝓕 ρ p u E B J) (hρ : 0 < ρ)
    (hσ : σ ^ 2 = 1) (t : Time) (x : Space) (i : Fin 3) :
    FluidFlow.materialDerivative 3 ⟨fun _ _ => ρ, fun t x => elsasserField 𝓕 ρ (-σ) (u t x) (B t x)⟩
        (fun t x => elsasserField 𝓕 ρ σ (u t x) (B t x) i) t x =
      -(ρ⁻¹ * ∂[i] (fun x => p t x + 𝓕.μ₀⁻¹ * (⟪B t x, B t x⟫_ℝ / 2)) x) := by
  have hp := h.differentiable_pressure
  have hu := h.differentiable_velocity
  have hB := h.lowFrequency.differentiable_magneticField
  have hμ := 𝓕.μ₀_pos
  set a := (√(𝓕.μ₀ * ρ))⁻¹ with ha
  have ha2 : a ^ 2 = 𝓕.μ₀⁻¹ * ρ⁻¹ := by
    rw [ha, inv_pow, Real.sq_sqrt (mul_pos hμ hρ).le, mul_inv]
  have hut := differentiable_fixedPosition hu x
  have hux := differentiable_fixedTime hu t
  have hBt := differentiable_fixedPosition hB x
  have hBx := differentiable_fixedTime hB t
  have huit : DifferentiableAt ℝ (fun t => u t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t (hut t)
  have hBit : DifferentiableAt ℝ (fun t => B t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t (hBt t)
  have huix : DifferentiableAt ℝ (fun x => u t x i) x := by fun_prop
  have hBix : DifferentiableAt ℝ (fun x => B t x i) x := by fun_prop
  have h1 := time_deriv_add_const_mul huit hBit (σ * a)
  have h2 (j : Fin 3) := deriv_add_const_mul huix hBix (σ * a) j
  have h3 := deriv_add_const_mul (differentiable_fixedTime hp t x)
    (differentiableAt_inner_self_div_two (hBx x)) 𝓕.μ₀⁻¹ i
  have hmom := h.momentum t x i
  have hlor := lorentz_eq (𝓕 := 𝓕) hBx (h.lowFrequency.ampere t x) i
  have hind := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i)
    (h.lowFrequency.ideal_induction hux (h.ohm t) x)
  simp only [curl_cross_apply hux hBx, h.div_magneticField, h.div_velocity, mul_zero, sub_zero,
    zero_add, ← Time.deriv_euclid hBt] at hind
  simp only [FluidFlow.materialDerivative_apply, Fin.sum_univ_three] at hmom hind hlor
  have hz (τ : ℝ) (t : Time) (x : Space) (j : Fin 3) :
      elsasserField 𝓕 ρ τ (u t x) (B t x) j = u t x j + τ * a * B t x j := by
    rw [ha, ← div_eq_mul_inv]
    rfl
  rw [FluidFlow.materialDerivative_apply]
  simp only [hz, h1, h2, h3, Fin.sum_univ_three]
  have h4 : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have h5 : 𝓕.μ₀ * 𝓕.μ₀⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
  have h6 : (J t x ⨯ₑ₃ B t x) i = 𝓕.μ₀⁻¹ * (𝓕.μ₀ * (J t x ⨯ₑ₃ B t x) i) := by
    rw [← mul_assoc, mul_comm 𝓕.μ₀⁻¹, h5, one_mul]
  rw [h6, hlor] at hmom
  have h7 : ∀ c : ℝ, σ * a * (σ * a) * c = 𝓕.μ₀⁻¹ * ρ⁻¹ * c := fun c => by
    rw [← ha2]
    linear_combination a ^ 2 * c * hσ
  linear_combination ρ⁻¹ * hmom + σ * a * hind - (∂ₜ (fun t => u t x i) t +
      u t x 0 * ∂[0] (fun x => u t x i) x + u t x 1 * ∂[1] (fun x => u t x i) x +
      u t x 2 * ∂[2] (fun x => u t x i) x) * h4 -
    h7 (B t x 0 * ∂[0] (fun x => B t x i) x + B t x 1 * ∂[1] (fun x => B t x i) x +
      B t x 2 * ∂[2] (fun x => B t x i) x)

/-!

## C. Travelling fields

-/

/-- The field `f` carried with the constant velocity `c`. -/
noncomputable def travellingField {M : Type} (c : EuclideanSpace ℝ (Fin 3)) (f : Space → M)
    (t : Time) (x : Space) : M := f (-(t.val • c) +ᵥ x)

/-- The space derivative of a travelling field is the travelling derivative. -/
lemma deriv_travellingField {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (c : EuclideanSpace ℝ (Fin 3)) {f : Space → M} (hf : Differentiable ℝ f) (t : Time)
    (x : Space) (j : Fin 3) :
    ∂[j] (travellingField c f t) x = travellingField c (∂[j] f) t x := by
  have h1 := (hf (-(t.val • c) +ᵥ x)).hasFDerivAt.comp x
    (differentiable_vadd (-(t.val • c)) x).hasFDerivAt
  rw [Space.deriv_eq]
  refine (congrArg (fun L => L (basis j)) h1.fderiv).trans ?_
  rw [fderiv_vadd, ContinuousLinearMap.comp_id]
  rfl

/-- The translation of the position by `-t c` is differentiable in time and position. -/
private lemma differentiable_translation (c : EuclideanSpace ℝ (Fin 3)) :
    Differentiable ℝ fun q : Time × Space => -(q.1.val • c) +ᵥ q.2 := by
  have h : (fun q : Time × Space => -(q.1.val • c) +ᵥ q.2) = fun q =>
      q.2 - q.1.val • ∑ j, c j • basis j := by
    funext q
    ext i
    simp [basis_apply, sub_eq_neg_add]
  rw [h]
  fun_prop

/-- A travelling field is a differentiable function of time and space. -/
lemma differentiable_travellingField {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (c : EuclideanSpace ℝ (Fin 3)) {f : Space → M} (hf : Differentiable ℝ f) :
    Differentiable ℝ ↿(travellingField c f) := hf.comp (differentiable_translation c)

/-- The rate of change of a travelling scalar field is `-(c ⬝ ∇)` of the field. -/
lemma time_deriv_travellingField (c : EuclideanSpace ℝ (Fin 3)) {f : Space → ℝ}
    (hf : Differentiable ℝ f) (t : Time) (x : Space) :
    ∂ₜ (fun t => travellingField c f t x) t = -∑ j, c j * ∂[j] (travellingField c f t) x := by
  have hw : Differentiable ℝ fun t : Time => -(t.val • c) := by fun_prop
  have hX : Differentiable ℝ fun t : Time => -(t.val • c) +ᵥ x :=
    differentiable_fixedPosition (f := fun t x => -(t.val • c) +ᵥ x)
      (differentiable_translation c) x
  have h1 := ChargedParticle.deriv_field_path hX (f := fun _ => f) (hf.comp differentiable_snd) t
  have h2 : ∂ₜᵥ (fun t : Time => -(t.val • c) +ᵥ x) t = -c := by
    rw [derivVec_vadd hw (differentiable_const x)]
    have h3 : ∂ₜ (fun t : Time => -(t.val • c)) t = -c := by
      refine deriv_comp_val (γ := fun r : ℝ => -(r • c)) ?_
      simpa using ((hasDerivAt_id t.val).smul_const c).fun_neg
    have h4 : ∂ₜᵥ (fun _ : Time => x) t = 0 := by simp [derivVec_eq]
    rw [h3, h4, add_zero]
  have h5 : ∂ₜ (fun _ : Time => f (-(t.val • c) +ᵥ x)) t = 0 := by simp [Time.deriv_eq]
  simp only [deriv_travellingField c hf]
  refine h1.trans ?_
  simp only [h2, h5, zero_add, PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rfl

/-!

## D. Travelling waves

-/

/-- The magnetic field `√(μ₀ ρ) b` with the shape `b`, carried with the velocity `c`. -/
noncomputable def alfvenWaveField (𝓕 : FreeSpace) (ρ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) : MagneticField :=
  fun t x => √(𝓕.μ₀ * ρ) • travellingField c b t x

/-- The velocity `c + σ b` of the fluid with the shape `b` of the disturbance, carried with the
velocity `c`. -/
noncomputable def alfvenWaveVelocity (σ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  c + σ • travellingField c b t x

/-- The pressure for which the sum of the pressure and the magnetic pressure is the constant
`P`. -/
noncomputable def alfvenWavePressure (𝓕 : FreeSpace) (ρ P : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) : ℝ :=
  P - 𝓕.μ₀⁻¹ * (⟪alfvenWaveField 𝓕 ρ c b t x, alfvenWaveField 𝓕 ρ c b t x⟫_ℝ / 2)

/-- In the travelling wave the Elsässer field with the sign opposite to `σ` is the constant `c`. The
other one is `c + 2 σ b` with the travelling shape `b`. -/
lemma elsasserField_alfvenWave (hρ : 0 < ρ) (σ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (b : Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space) :
    elsasserField 𝓕 ρ (-σ) (alfvenWaveVelocity σ c b t x) (alfvenWaveField 𝓕 ρ c b t x) = c ∧
      elsasserField 𝓕 ρ σ (alfvenWaveVelocity σ c b t x) (alfvenWaveField 𝓕 ρ c b t x) =
        c + (2 * σ) • travellingField c b t x := by
  have hg : √(𝓕.μ₀ * ρ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos 𝓕.μ₀_pos hρ)).ne'
  simp only [elsasserField, alfvenWaveVelocity, alfvenWaveField, smul_smul, div_mul_cancel₀ _ hg]
  constructor <;> module

variable {P : ℝ} {c : EuclideanSpace ℝ (Fin 3)} {b : Space → EuclideanSpace ℝ (Fin 3)}

/-- The time derivative of a field that travels with the velocity `c` is `-(c ⬝ ∇) b`, for each
component. -/
private lemma travelling_component (hb : Differentiable ℝ b) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => travellingField c b t x i) t =
      -∑ j, c j * ∂[j] (fun x => travellingField c b t x i) x :=
  time_deriv_travellingField c (f := fun x => b x i) (by fun_prop) t x

/-- A constant factor can be taken out of the derivative of the travelling field in the position. -/
private lemma deriv_const_mul_travelling (hb : Differentiable ℝ b) (g : ℝ) (t : Time) (x : Space)
    (i j : Fin 3) : ∂[j] (fun x => g * travellingField c b t x i) x =
      g * ∂[j] (fun x => travellingField c b t x i) x := by
  have h := differentiable_fixedTime (differentiable_travellingField c hb) t
  have h1 : DifferentiableAt ℝ (fun x => travellingField c b t x i) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_const_mul h1]
  rfl

/-- A constant factor can be taken out of the time derivative of the travelling field. -/
private lemma time_deriv_const_mul_travelling (hb : Differentiable ℝ b) (g : ℝ) (t : Time)
    (x : Space) (i : Fin 3) : ∂ₜ (fun t => g * travellingField c b t x i) t =
      g * ∂ₜ (fun t => travellingField c b t x i) t := by
  have h1 : DifferentiableAt ℝ (fun t => travellingField c b t x i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp t
      (differentiable_fixedPosition (differentiable_travellingField c hb) x t)
  simp only [Time.deriv_eq]
  rw [fderiv_const_mul h1]
  rfl

/-- A field without divergence that travels with a constant velocity has no divergence, written as a
sum of derivatives. -/
private lemma sum_deriv_travelling (hb : Differentiable ℝ b) (hdiv : ∀ x, (∇ ⬝ b) x = 0) (t : Time)
    (x : Space) : ∑ i, ∂[i] (fun x => travellingField c b t x i) x = 0 := by
  have h (i : Fin 3) : ∂[i] (fun x => travellingField c b t x i) x =
      ∂[i] (fun x => b x i) (-(t.val • c) +ᵥ x) :=
    deriv_travellingField c (f := fun x => b x i) (by fun_prop) t x i
  simp only [h]
  exact hdiv _

/-- An additive constant does not change the derivative. -/
private lemma deriv_const_add {f : Space → ℝ} (a : ℝ) (x : Space) (j : Fin 3) :
    ∂[j] (fun x => a + f x) x = ∂[j] f x := by
  simp only [Space.deriv_eq, fderiv_const_add]

/-- The field of the travelling wave is differentiable in time and space. -/
private lemma differentiable_alfvenWaveField (hb : Differentiable ℝ b) :
    Differentiable ℝ ↿(alfvenWaveField 𝓕 ρ c b) :=
  (differentiable_travellingField c hb).fun_const_smul (√(𝓕.μ₀ * ρ))

/-- The velocity in the travelling wave is differentiable in time and space. -/
private lemma differentiable_alfvenWaveVelocity (hb : Differentiable ℝ b) :
    Differentiable ℝ ↿(alfvenWaveVelocity σ c b) :=
  ((differentiable_travellingField c hb).fun_const_smul σ).const_add c

/-- The pressure in the travelling wave is differentiable in time and space. -/
private lemma differentiable_alfvenWavePressure (hb : Differentiable ℝ b) :
    Differentiable ℝ ↿(alfvenWavePressure 𝓕 ρ P c b) := by
  have hB := differentiable_alfvenWaveField (𝓕 := 𝓕) (ρ := ρ) (c := c) hb
  have h1 : Differentiable ℝ fun q : Time × Space =>
      ⟪alfvenWaveField 𝓕 ρ c b q.1 q.2, alfvenWaveField 𝓕 ρ c b q.1 q.2⟫_ℝ := hB.inner ℝ hB
  have h2 : Differentiable ℝ fun q : Time × Space => P - 𝓕.μ₀⁻¹ *
      (⟪alfvenWaveField 𝓕 ρ c b q.1 q.2, alfvenWaveField 𝓕 ρ c b q.1 q.2⟫_ℝ / 2) := by fun_prop
  exact h2

/-- The field and the velocity of the travelling wave have no divergence if the shape has none. -/
private lemma div_alfvenWave (hb : Differentiable ℝ b) (hdiv : ∀ x, (∇ ⬝ b) x = 0) (t : Time)
    (x : Space) : (∇ ⬝ alfvenWaveField 𝓕 ρ c b t) x = 0 ∧
      (∇ ⬝ alfvenWaveVelocity σ c b t) x = 0 := by
  have hB (i : Fin 3) (x : Space) :
      alfvenWaveField 𝓕 ρ c b t x i = √(𝓕.μ₀ * ρ) * travellingField c b t x i := rfl
  have hu (i : Fin 3) (x : Space) :
      alfvenWaveVelocity σ c b t x i = c i + σ * travellingField c b t x i := rfl
  constructor <;>
  simp only [Space.div, hB, hu, deriv_const_add, deriv_const_mul_travelling hb, ← Finset.mul_sum,
    sum_deriv_travelling hb hdiv, mul_zero]

/-- The gradient of the pressure in the travelling wave is opposite to that of the magnetic
pressure. -/
private lemma deriv_alfvenWavePressure (hb : Differentiable ℝ b) (t : Time) (x : Space)
    (i : Fin 3) : ∂[i] (alfvenWavePressure 𝓕 ρ P c b t) x = -(𝓕.μ₀⁻¹ * ∂[i] (fun x =>
      ⟪alfvenWaveField 𝓕 ρ c b t x, alfvenWaveField 𝓕 ρ c b t x⟫_ℝ / 2) x) := by
  have hq := differentiableAt_inner_self_div_two
    (differentiable_fixedTime (differentiable_alfvenWaveField (𝓕 := 𝓕) (ρ := ρ) (c := c) hb) t x)
  have h1 := ((hq.hasFDerivAt.const_mul 𝓕.μ₀⁻¹).const_sub P).fderiv
  simp only [Space.deriv_eq]
  exact congrArg (fun L => L (basis i)) h1

/-- A magnetic field of any shape and amplitude without divergence moves through an incompressible
fluid without change of form. The fluid has the velocity `c + σ b` with `σ = 1` or `σ = -1`, where
`√(μ₀ ρ) b` is the magnetic field, and the total pressure is constant. -/
lemma isIncompressibleMHD_alfvenWave (hρ : 0 < ρ) (hσ : σ ^ 2 = 1) (hb : Differentiable ℝ b)
    (hdiv : ∀ x, (∇ ⬝ b) x = 0) :
    IsIncompressibleMHD 𝓕 ρ (alfvenWavePressure 𝓕 ρ P c b) (alfvenWaveVelocity σ c b)
      (fun t x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x))
      (alfvenWaveField 𝓕 ρ c b) (fun t => 𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) := by
  have hμ := 𝓕.μ₀_pos
  have hg : √(𝓕.μ₀ * ρ) ^ 2 = 𝓕.μ₀ * ρ := Real.sq_sqrt (mul_pos hμ hρ).le
  set g := √(𝓕.μ₀ * ρ)
  have hB' := differentiable_alfvenWaveField (𝓕 := 𝓕) (ρ := ρ) (c := c) hb
  have hu' := differentiable_alfvenWaveVelocity (σ := σ) (c := c) hb
  have hBd := differentiable_fixedTime hB'
  have hud := differentiable_fixedTime hu'
  have hB (i : Fin 3) (t : Time) (x : Space) :
      alfvenWaveField 𝓕 ρ c b t x i = g * travellingField c b t x i := rfl
  have hu (i : Fin 3) (t : Time) (x : Space) :
      alfvenWaveVelocity σ c b t x i = c i + σ * travellingField c b t x i := rfl
  have hdiv' := div_alfvenWave (𝓕 := 𝓕) (ρ := ρ) (σ := σ) (c := c) hb hdiv
  have hdB (t : Time) (x : Space) := (hdiv' t x).1
  have hdu (t : Time) (x : Space) := (hdiv' t x).2
  have hampere (t : Time) (x : Space) : (∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x =
      𝓕.μ₀ • (𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x := by
    rw [Pi.smul_apply, smul_inv_smul₀ hμ.ne']
  have hE' : Differentiable ℝ
      ↿(fun t x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x)) := by
    have h1 := (differentiable_fun_cross hu' hB').neg
    exact h1
  refine ⟨⟨fun t x => ?_, hampere, hE', hB'⟩, hdB, hdu, fun t x i => ?_,
    fun t x => neg_add_cancel _, differentiable_alfvenWavePressure hb, hu'⟩
  · have hc : (∇ ⨯ fun x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x)) x =
        -(∇ ⨯ fun x => alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x) x :=
      congrFun (curl_neg _ (differentiable_fun_cross (hud t) (hBd t))) x
    rw [hc, neg_neg]
    ext i
    rw [← Time.deriv_euclid (differentiable_fixedPosition hB' x), curl_cross_apply (hud t) (hBd t),
      hdB, hdu]
    simp only [hB, hu, deriv_const_add, deriv_const_mul_travelling hb,
      time_deriv_const_mul_travelling hb, travelling_component hb, Fin.sum_univ_three]
    ring
  · have hlor := lorentz_eq (hBd t) (hampere t x) i
    have htime : ∂ₜ (fun t => c i + σ * travellingField c b t x i) t =
        σ * ∂ₜ (fun t => travellingField c b t x i) t := by
      rw [← time_deriv_const_mul_travelling hb]
      simp only [Time.deriv_eq, fderiv_const_add]
    rw [deriv_alfvenWavePressure hb]
    simp only [FluidFlow.materialDerivative_apply, hu, hB, htime, deriv_const_add,
      deriv_const_mul_travelling hb, travelling_component hb, Fin.sum_univ_three] at hlor ⊢
    have hμ' : 𝓕.μ₀ * 𝓕.μ₀⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
    set w := travellingField c b t
    set S := w x 0 * ∂[0] (fun x => w x i) x + w x 1 * ∂[1] (fun x => w x i) x +
      w x 2 * ∂[2] (fun x => w x i) x
    linear_combination ρ * S * hσ - 𝓕.μ₀⁻¹ * hlor - 𝓕.μ₀⁻¹ * S * hg - (ρ * S -
      ((𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x) i) * hμ'

/-- If the strength of the magnetic field is uniform, the pressure is uniform and the travelling
wave is also a solution for an ideal gas with any adiabatic exponent. -/
lemma isIdealMHD_alfvenWave (hρ : 0 < ρ) (hσ : σ ^ 2 = 1) (hb : Differentiable ℝ b)
    (hdiv : ∀ x, (∇ ⬝ b) x = 0) {K : ℝ} (hK : ∀ x, ⟪b x, b x⟫_ℝ = K) (γ : ℝ) :
    IsIdealMHD 𝓕 γ ⟨fun _ _ => ρ, alfvenWaveVelocity σ c b⟩ (alfvenWavePressure 𝓕 ρ P c b)
      (fun t x => -(alfvenWaveVelocity σ c b t x ⨯ₑ₃ alfvenWaveField 𝓕 ρ c b t x))
      (alfvenWaveField 𝓕 ρ c b) (fun t => 𝓕.μ₀⁻¹ • ∇ ⨯ alfvenWaveField 𝓕 ρ c b t) := by
  have h := isIncompressibleMHD_alfvenWave (𝓕 := 𝓕) (P := P) (c := c) hρ hσ hb hdiv
  have hp : alfvenWavePressure 𝓕 ρ P c b = fun _ _ => P - 𝓕.μ₀⁻¹ * (𝓕.μ₀ * ρ * K / 2) := by
    funext t x
    rw [alfvenWavePressure, alfvenWaveField, real_inner_smul_left, real_inner_smul_right,
      travellingField, hK, ← mul_assoc, Real.mul_self_sqrt (mul_pos 𝓕.μ₀_pos hρ).le]
  have hud (t : Time) : Differentiable ℝ (alfvenWaveVelocity σ c b t) :=
    ((differentiable_fixedTime (differentiable_travellingField c hb) t).fun_const_smul
      _).const_add _
  refine IsIdealMHD.of_apply h.lowFrequency h.div_magneticField (fun t x => ?_) h.momentum h.ohm
    (fun t x => ?_) (differentiable_const ρ) h.differentiable_pressure h.differentiable_velocity
  · have h1 := congrFun (div_smul _ ρ (hud t)) x
    rw [Pi.smul_apply, h.div_velocity, smul_zero] at h1
    have h2 : ∂ₜ (fun _ : Time => ρ) t = 0 := by simp [Time.deriv_eq]
    rw [h2, zero_add]
    exact h1
  · rw [h.div_velocity, mul_zero, add_zero, hp]
    simp [FluidFlow.materialDerivative_apply, Time.deriv_eq, Space.deriv_eq]

end FluidDynamics
