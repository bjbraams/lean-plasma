/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Plasma.Electromagnetism.ThreeDimension.Energy
/-!

# Reduced magnetohydrodynamics

The equations for slow motion in a strong uniform magnetic field.

## i. Overview

In a strong uniform magnetic field `B₀ e_z` the slow motion of a plasma is described by two scalar
functions. The magnetic field is `B = B₀ e_z + ∇ψ ⨯ e_z` with the flux function `ψ`, and the
velocity is `u = e_z ⨯ ∇χ` with the stream function `χ`. The derivative along the magnetic field and
the derivative along the motion then are `B ⬝ ∇f = B₀ ∂_z f - [ψ, f]` and `u ⬝ ∇f = [χ, f]` with the
bracket `[f, g] = ∂_x f ∂_y g - ∂_y f ∂_x g`.

The flux function obeys Ohm's law along the magnetic field, and the vorticity `w = Δ⊥ χ` obeys the
component of the equation of motion along the axis, with the current density `J_z = -Δ⊥ ψ / μ₀`:
`∂ψ/∂t + [χ, ψ] + B₀ ∂_z χ = (η / μ₀) Δ⊥ ψ` and `ρ (∂w/∂t + [χ, w]) = B₀ ∂_z J_z - [ψ, J_z]`. The
model assumes constant density and neglects the derivatives along the axis in comparison with the
perpendicular derivatives.

A plane wave is an exact solution without resistivity if it satisfies the dispersion relation
`ω² = k_z² B₀² / (μ₀ ρ)` of the shear Alfvén wave. The nonlinear terms vanish for a single plane
wave of any amplitude.

## ii. Key results

- `Plasma.poissonBracket` : The bracket.
- `Plasma.inner_reducedMagneticField_grad`, `Plasma.inner_reducedVelocity_grad` : The derivatives
  along the magnetic field and along the motion.
- `Plasma.IsReducedMHD` : The equations of the model.
- `Plasma.isReducedMHD_planeWave_iff` : The plane waves.
- `Plasma.reducedMHD_dispersion` : The dispersion relation.

## iii. Table of contents

- A. The fields and the bracket
- B. The equations
- C. Plane waves

## iv. References

* H. R. Strauss, Nonlinear, three-dimensional magnetohydrodynamics of noncircular tokamaks.
  [ref: strauss_1976]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

/-!

## A. The fields and the bracket

-/

/-- The bracket `∂_x f ∂_y g - ∂_y f ∂_x g`. -/
noncomputable def poissonBracket (f g : Space → ℝ) (x : Space) : ℝ :=
  ∂[0] f x * ∂[1] g x - ∂[1] f x * ∂[0] g x

/-- The Laplace operator `∂_x² + ∂_y²` in the plane perpendicular to the axis. -/
noncomputable def perpLaplacian (f : Space → ℝ) (x : Space) : ℝ :=
  ∂[0] (fun x => ∂[0] f x) x + ∂[1] (fun x => ∂[1] f x) x

/-- The bracket is antisymmetric. -/
lemma poissonBracket_swap (f g : Space → ℝ) (x : Space) :
    poissonBracket g f x = -poissonBracket f g x := by
  rw [poissonBracket, poissonBracket]
  ring

/-- The magnetic field `B₀ e_z + ∇ψ ⨯ e_z`. -/
noncomputable def reducedMagneticField (B₀ : ℝ) (ψ : Space → ℝ) (x : Space) :
    EuclideanSpace ℝ (Fin 3) := !₂[∂[1] ψ x, -∂[0] ψ x, B₀]

/-- The velocity `e_z ⨯ ∇χ`. -/
noncomputable def reducedVelocity (χ : Space → ℝ) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-∂[1] χ x, ∂[0] χ x, 0]

/-- The magnetic field in terms of the cross product with the axis. -/
lemma reducedMagneticField_eq (B₀ : ℝ) (ψ : Space → ℝ) (x : Space) :
    reducedMagneticField B₀ ψ x = B₀ • !₂[0, 0, 1] + ∇ ψ x ⨯ₑ₃ !₂[0, 0, 1] := by
  apply ext_three <;>
  simp only [reducedMagneticField, PiLp.add_apply, PiLp.smul_apply, cross_apply_zero,
    cross_apply_one, cross_apply_two, grad_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] <;>
  ring

/-- The velocity in terms of the cross product with the axis. -/
lemma reducedVelocity_eq (χ : Space → ℝ) (x : Space) :
    reducedVelocity χ x = !₂[0, 0, 1] ⨯ₑ₃ ∇ χ x := by
  apply ext_three <;>
  simp only [reducedVelocity, cross_apply_zero, cross_apply_one, cross_apply_two, grad_apply,
    Fin.isValue, Matrix.cons_val] <;>
  ring

/-- The derivative along the magnetic field is the sum of the derivative along the guide field and
the derivative along the perpendicular field, `B ⬝ ∇f = B₀ ∂_z f - [ψ, f]`. -/
lemma inner_reducedMagneticField_grad (B₀ : ℝ) (ψ f : Space → ℝ) (x : Space) :
    ⟪reducedMagneticField B₀ ψ x, ∇ f x⟫_ℝ = B₀ * ∂[2] f x - poissonBracket ψ f x := by
  simp only [inner_eq_three, reducedMagneticField, grad_apply, poissonBracket, Fin.isValue,
    Matrix.cons_val]
  ring

/-- The derivative along the motion of the fluid, `u ⬝ ∇f = [χ, f]`. -/
lemma inner_reducedVelocity_grad (χ f : Space → ℝ) (x : Space) :
    ⟪reducedVelocity χ x, ∇ f x⟫_ℝ = poissonBracket χ f x := by
  simp only [inner_eq_three, reducedVelocity, grad_apply, poissonBracket, Fin.isValue,
    Matrix.cons_val]
  ring

/-- The component of the vorticity along the axis is `Δ⊥ χ`. -/
lemma curl_reducedVelocity_two (χ : Space → ℝ) (x : Space) :
    (∇ ⨯ reducedVelocity χ) x 2 = perpLaplacian χ x := by
  have h : ∂[1] (fun x => reducedVelocity χ x 0) x = -∂[1] (fun x => ∂[1] χ x) x := by
    simp only [reducedVelocity, Space.deriv_eq, Fin.isValue, Matrix.cons_val]
    rw [fderiv_fun_neg]
    rfl
  have h2 : (∇ ⨯ reducedVelocity χ) x 2 = ∂[0] (fun x => reducedVelocity χ x 1) x -
      ∂[1] (fun x => reducedVelocity χ x 0) x := rfl
  rw [h2, h, perpLaplacian, sub_neg_eq_add]
  rfl

/-- The component of the curl of the magnetic field along the axis is `-Δ⊥ ψ`. -/
lemma curl_reducedMagneticField_two (B₀ : ℝ) (ψ : Space → ℝ) (x : Space) :
    (∇ ⨯ reducedMagneticField B₀ ψ) x 2 = -perpLaplacian ψ x := by
  have h : ∂[0] (fun x => reducedMagneticField B₀ ψ x 1) x = -∂[0] (fun x => ∂[0] ψ x) x := by
    simp only [reducedMagneticField, Space.deriv_eq, Fin.isValue, Matrix.cons_val]
    rw [fderiv_fun_neg]
    rfl
  have h2 : (∇ ⨯ reducedMagneticField B₀ ψ) x 2 = ∂[0] (fun x => reducedMagneticField B₀ ψ x 1) x -
      ∂[1] (fun x => reducedMagneticField B₀ ψ x 0) x := rfl
  rw [h2, h, perpLaplacian, neg_add, sub_eq_add_neg]
  rfl

/-!

## B. The equations

-/

/-- The equations of reduced magnetohydrodynamics for the stream function `χ` and the flux function
`ψ`, with the mass density `ρ`, the resistivity `η` and the guide field `B₀`. -/
structure IsReducedMHD (𝓕 : FreeSpace) (ρ η B₀ : ℝ) (χ ψ : Time → Space → ℝ) : Prop where
  /-- Ohm's law along the magnetic field. -/
  flux : ∀ t x, ∂ₜ (fun t => ψ t x) t + poissonBracket (χ t) (ψ t) x + B₀ * ∂[2] (χ t) x =
    η / 𝓕.μ₀ * perpLaplacian (ψ t) x
  /-- The evolution of the vorticity. -/
  vorticity : ∀ t x, ρ * (∂ₜ (fun t => perpLaplacian (χ t) x) t +
    poissonBracket (χ t) (perpLaplacian (χ t)) x) =
      B₀ * ∂[2] (fun x => -(perpLaplacian (ψ t) x / 𝓕.μ₀)) x -
        poissonBracket (ψ t) (fun x => -(perpLaplacian (ψ t) x / 𝓕.μ₀)) x
  /-- The stream function has three continuous derivatives in time and space. -/
  contDiff_stream : ContDiff ℝ 3 ↿χ
  /-- The flux function has three continuous derivatives in time and space. -/
  contDiff_flux : ContDiff ℝ 3 ↿ψ

/-!

## C. Plane waves

-/

/-- The phase `k ⬝ x - ω t`. -/
noncomputable def wavePhase (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) (x : Space) : ℝ :=
  k 0 * x 0 + k 1 * x 1 + k 2 * x 2 - ω * t.val

/-- The derivative in the position of a function of the phase `k ⬝ x - ω t` is `k_i` times the
derivative of the function. -/
private lemma deriv_comp_wavePhase (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) (x : Space) {g : ℝ → ℝ}
    {g' : ℝ} (hg : HasDerivAt g g' (wavePhase k ω t x)) (i : Fin 3) :
    ∂[i] (fun x => g (wavePhase k ω t x)) x = k i * g' := by
  have hx (j : Fin 3) : HasFDerivAt (fun x : Space => x j) (fderiv ℝ (fun x : Space => x j) x) x :=
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x j) x).hasFDerivAt
  have hθ : HasFDerivAt (wavePhase k ω t) _ x :=
    ((((hx 0).const_mul (k 0)).fun_add ((hx 1).const_mul (k 1))).fun_add
      ((hx 2).const_mul (k 2))).sub_const (ω * t.val)
  have hd (j : Fin 3) : fderiv ℝ (fun x : Space => x j) x (basis i) = if i = j then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
  have h : HasFDerivAt (fun x => g (wavePhase k ω t x)) _ x := hg.comp_hasFDerivAt x hθ
  rw [Space.deriv_eq, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hd]
  fin_cases i <;> simp [mul_comm]

/-- The time derivative of a function of the phase `k ⬝ x - ω t` is `-ω` times the derivative of the
function. -/
private lemma time_deriv_comp_wavePhase (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) (x : Space) {g : ℝ → ℝ}
    {g' : ℝ} (hg : HasDerivAt g g' (wavePhase k ω t x)) :
    ∂ₜ (fun t => g (wavePhase k ω t x)) t = -(ω * g') := by
  have h1 : HasDerivAt (fun s : ℝ => k 0 * x 0 + k 1 * x 1 + k 2 * x 2 - ω * s) (-ω) t.val := by
    simpa using ((hasDerivAt_id t.val).const_mul ω).const_sub (k 0 * x 0 + k 1 * x 1 + k 2 * x 2)
  have h2 := hg.comp (h := fun s : ℝ => k 0 * x 0 + k 1 * x 1 + k 2 * x 2 - ω * s) t.val h1
  refine (Time.deriv_comp_toRealCLE_of_hasDerivAt _ t _ h2).trans ?_
  ring

/-- The plane wave `a cos (k ⬝ x - ω t)`. -/
noncomputable def planeWaveField (a : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) (x : Space) : ℝ :=
  a * Real.cos (wavePhase k ω t x)

/-- The plane wave is a smooth function of time and space. -/
lemma contDiff_planeWaveField {n : WithTop ℕ∞} (a : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) :
    ContDiff ℝ n ↿(planeWaveField a k ω) := by
  have h1 (i : Fin 3) : ContDiff ℝ n fun q : Time × Space => k i * q.2 i :=
    contDiff_const.mul (by fun_prop)
  have h2 : ContDiff ℝ n fun q : Time × Space => ω * q.1.val := contDiff_const.mul (by fun_prop)
  exact contDiff_const.mul (((((h1 0).add (h1 1)).add (h1 2)).sub h2).cos)

/-- The derivative of `a cos θ` is `-a sin θ`. -/
private lemma hasDerivAt_mul_cos (a θ : ℝ) :
    HasDerivAt (fun θ => a * Real.cos θ) (-(a * Real.sin θ)) θ := by
  simpa using (Real.hasDerivAt_cos θ).const_mul a

/-- The derivative of `a sin θ` is `a cos θ`. -/
private lemma hasDerivAt_mul_sin (a θ : ℝ) :
    HasDerivAt (fun θ => a * Real.sin θ) (a * Real.cos θ) θ := (Real.hasDerivAt_sin θ).const_mul a

/-- The derivative of the plane wave `a cos (k ⬝ x - ω t)` in the position. -/
private lemma deriv_planeWaveField (a : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) (x : Space)
    (i : Fin 3) :
    ∂[i] (planeWaveField a k ω t) x = -(k i * a) * Real.sin (wavePhase k ω t x) := by
  refine (deriv_comp_wavePhase k ω t x (hasDerivAt_mul_cos a _) i).trans ?_
  ring

/-- The perpendicular Laplace operator multiplies a plane wave by `-k⊥²`. -/
lemma perpLaplacian_planeWaveField (a : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) :
    perpLaplacian (planeWaveField a k ω t) = planeWaveField (-((k 0 ^ 2 + k 1 ^ 2) * a)) k ω t := by
  funext x
  have h (i : Fin 3) : ∂[i] (fun x => ∂[i] (planeWaveField a k ω t) x) x =
      -(k i ^ 2 * a) * Real.cos (wavePhase k ω t x) := by
    simp only [deriv_planeWaveField]
    refine (deriv_comp_wavePhase k ω t x (hasDerivAt_mul_sin _ _) i).trans ?_
    ring
  rw [perpLaplacian, h, h, planeWaveField]
  ring

/-- The bracket of two plane waves with the same phase vanishes. -/
lemma poissonBracket_planeWaveField (a b : ℝ) (k : Fin 3 → ℝ) (ω : ℝ) (t : Time) (x : Space) :
    poissonBracket (planeWaveField a k ω t) (planeWaveField b k ω t) x = 0 := by
  simp only [poissonBracket, deriv_planeWaveField]
  ring

/-- There are a time and a point at which the sine of the phase of a wave is one, if the wavevector
has a perpendicular component. -/
private lemma exists_sin_wavePhase_eq_one {k : Fin 3 → ℝ} (hk : k 0 ^ 2 + k 1 ^ 2 ≠ 0) (ω : ℝ) :
    ∃ t x, Real.sin (wavePhase k ω t x) = 1 := by
  set r := Real.pi / 2 / (k 0 ^ 2 + k 1 ^ 2)
  refine ⟨0, (r * k 0) • Space.basis 0 + (r * k 1) • Space.basis 1, ?_⟩
  have h1 : wavePhase k ω 0 ((r * k 0) • Space.basis 0 + (r * k 1) • Space.basis 1) =
      Real.pi / 2 := by
    have h2 : r * (k 0 ^ 2 + k 1 ^ 2) = Real.pi / 2 := div_mul_cancel₀ _ hk
    rw [← h2]
    simp [wavePhase, Space.basis_apply]
    ring
  rw [h1, Real.sin_pi_div_two]

/-- Two plane waves with the amplitudes `c` of the stream function and `a` of the flux function are
a solution without resistivity if and only if the amplitudes satisfy two linear equations. -/
lemma isReducedMHD_planeWave_iff {𝓕 : FreeSpace} {ρ B₀ a c ω : ℝ} {k : Fin 3 → ℝ}
    (hk : k 0 ^ 2 + k 1 ^ 2 ≠ 0) :
    IsReducedMHD 𝓕 ρ 0 B₀ (planeWaveField c k ω) (planeWaveField a k ω) ↔
      ω * a = B₀ * k 2 * c ∧ 𝓕.μ₀ * ρ * ω * c = B₀ * k 2 * a := by
  have hμ := 𝓕.μ₀_ne_zero
  have hJ (t : Time) : (fun x => -(planeWaveField (-((k 0 ^ 2 + k 1 ^ 2) * a)) k ω t x / 𝓕.μ₀)) =
      planeWaveField ((k 0 ^ 2 + k 1 ^ 2) * a / 𝓕.μ₀) k ω t := by
    funext x
    simp only [planeWaveField]
    ring
  have ht (a : ℝ) (t : Time) (x : Space) : ∂ₜ (fun t => planeWaveField a k ω t x) t =
      ω * a * Real.sin (wavePhase k ω t x) := by
    refine (time_deriv_comp_wavePhase k ω t x (hasDerivAt_mul_cos a _)).trans ?_
    ring
  obtain ⟨t₀, x₀, h₀⟩ := exists_sin_wavePhase_eq_one hk ω
  have hflux (t : Time) (x : Space) : ∂ₜ (fun t => planeWaveField a k ω t x) t +
      poissonBracket (planeWaveField c k ω t) (planeWaveField a k ω t) x +
        B₀ * ∂[2] (planeWaveField c k ω t) x -
          0 / 𝓕.μ₀ * perpLaplacian (planeWaveField a k ω t) x =
      (ω * a - B₀ * k 2 * c) * Real.sin (wavePhase k ω t x) := by
    rw [ht, poissonBracket_planeWaveField, deriv_planeWaveField]
    ring
  have hvort (t : Time) (x : Space) :
      ρ * (∂ₜ (fun t => perpLaplacian (planeWaveField c k ω t) x) t +
      poissonBracket (planeWaveField c k ω t) (perpLaplacian (planeWaveField c k ω t)) x) -
        (B₀ * ∂[2] (fun x => -(perpLaplacian (planeWaveField a k ω t) x / 𝓕.μ₀)) x -
          poissonBracket (planeWaveField a k ω t)
            (fun x => -(perpLaplacian (planeWaveField a k ω t) x / 𝓕.μ₀)) x) =
      -((k 0 ^ 2 + k 1 ^ 2) / 𝓕.μ₀ * (𝓕.μ₀ * ρ * ω * c - B₀ * k 2 * a)) *
        Real.sin (wavePhase k ω t x) := by
    simp only [perpLaplacian_planeWaveField, hJ, poissonBracket_planeWaveField, ht,
      deriv_planeWaveField]
    field_simp
    ring
  constructor
  · intro h
    have h1 := hflux t₀ x₀
    have h2 := hvort t₀ x₀
    rw [h₀, mul_one, sub_eq_zero.mpr (h.flux t₀ x₀)] at h1
    rw [h₀, mul_one, sub_eq_zero.mpr (h.vorticity t₀ x₀), eq_comm, neg_eq_zero, mul_eq_zero,
      or_iff_right (div_ne_zero hk hμ)] at h2
    exact ⟨sub_eq_zero.mp h1.symm, sub_eq_zero.mp h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t x => sub_eq_zero.mp ?_, fun t x => sub_eq_zero.mp ?_,
      contDiff_planeWaveField c k ω, contDiff_planeWaveField a k ω⟩
    · rw [hflux, h1, sub_self, zero_mul]
    · rw [hvort, h2, sub_self, mul_zero, neg_zero, zero_mul]

/-- A plane wave with nonzero amplitudes exists if and only if the frequency satisfies the
dispersion relation `ω² = k_z² B₀² / (μ₀ ρ)` of the shear Alfvén wave. -/
lemma reducedMHD_dispersion {𝓕 : FreeSpace} {ρ B₀ ω : ℝ} (hρ : 0 < ρ) {k : Fin 3 → ℝ}
    (hk : k 0 ^ 2 + k 1 ^ 2 ≠ 0) :
    (∃ c a, (c ≠ 0 ∨ a ≠ 0) ∧
      IsReducedMHD 𝓕 ρ 0 B₀ (planeWaveField c k ω) (planeWaveField a k ω)) ↔
        ω ^ 2 = k 2 ^ 2 * (B₀ ^ 2 / (𝓕.μ₀ * ρ)) := by
  have hμ := 𝓕.μ₀_pos
  have hμρ : 𝓕.μ₀ * ρ ≠ 0 := (mul_pos hμ hρ).ne'
  simp only [isReducedMHD_planeWave_iff hk]
  rw [mul_div_assoc', eq_div_iff hμρ]
  constructor
  · rintro ⟨c, a, hne, h1, h2⟩
    have hc : c * (ω ^ 2 * (𝓕.μ₀ * ρ) - k 2 ^ 2 * B₀ ^ 2) = 0 := by
      linear_combination ω * h2 + B₀ * k 2 * h1
    have ha : a * (ω ^ 2 * (𝓕.μ₀ * ρ) - k 2 ^ 2 * B₀ ^ 2) = 0 := by
      linear_combination 𝓕.μ₀ * ρ * ω * h1 + B₀ * k 2 * h2
    rcases hne with hne | hne
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hne)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hne)
  · intro h
    rcases eq_or_ne (B₀ * k 2) 0 with h0 | h0
    · have hω : ω = 0 := by
        have h1 : ω ^ 2 * (𝓕.μ₀ * ρ) = 0 := by rw [h, ← mul_pow, mul_comm, h0, zero_pow two_ne_zero]
        simpa [hμρ] using h1
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0], by simp [hω]⟩
    · refine ⟨ω, B₀ * k 2, Or.inr h0, by ring, ?_⟩
      linear_combination h

end Plasma
