/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.FluidDynamics.Magnetohydrodynamics.DisplacementEnergy
public import Alpha.Plasma.Equilibrium.CylindricalPinch
public import Alpha.Plasma.Magnetohydrodynamics.SuydamCriterion
/-!

# Newcomb's energy of a screw pinch

The energy of a displacement of a cylinder after minimization over two components.

## i. Overview

A cylindrical screw pinch has the azimuthal field `B_θ(r)`, the axial field `B_z(r)` and the
pressure `p(r)`. A displacement with the azimuthal mode number `m` and the axial wave number `k` has
the components

`ξ_r = u(r) cos (m θ + k z)`, `ξ_θ = v(r) sin (m θ + k z)`, `ξ_z = w(r) sin (m θ + k z)`.

The potential energy of ideal magnetohydrodynamics is half the integral of
`Q² / μ₀ - ξ ⬝ (J ⨯ Q) + (ξ ⬝ ∇p) ∇ ⬝ ξ + γ p (∇ ⬝ ξ)²` with `Q = ∇ ⨯ (ξ ⨯ B)`. This module
evaluates the integral over the cylindrical shell `a < r < b` and over one period `L` along the
axis. With `F = k B_z + m B_θ / r`, `N = k² r² + m²` and `η = v B_z - w B_θ` it is `π L / μ₀` times

`∫ (f u'² + g u²) dr + [h u²]ₐᵇ`
`+ ∫ (N η + r u' (m B_z - k r B_θ) + u (m B_z + k r B_θ))² / (r N) dr`
`+ ∫ μ₀ γ p r (u' + u / r + m v / r + k w)² dr`

with Newcomb's coefficients `f = r³ F² / N` and `g`, and with `h = (k² r² B_z² - m² B_θ²) / N`. The
last two integrals are nonnegative for `γ p ≥ 0`. Where `F ≠ 0` the components `v` and `w` can be
chosen such that both vanish. The least energy for a given radial displacement `u` that vanishes at
the two radii is thus Newcomb's one-dimensional energy.

The displacement is differentiable in the whole space. The existence of such a displacement for
given functions `u`, `v` and `w` is not discussed. The components that minimize the energy contain
`u'`.

## ii. Key results

- `Plasma.IsHelicalDisplacement` : Displacements with one mode number and one wave number.
- `Plasma.IsHelicalDisplacement.displacementField_eq` : The change of the magnetic field.
- `Plasma.IsHelicalDisplacement.integral_energyDensity_eq` : The energy of the displacement.
- `Plasma.IsHelicalDisplacement.radialEnergy_le` : Newcomb's energy is a lower bound.
- `Plasma.ScrewPinch.minimizing_components` : The components that minimize the energy density.
- `Plasma.IsHelicalDisplacement.shellEnergy_eq_radialEnergy` : The lower bound is attained.

## iii. Table of contents

- A. Vectors in the cylindrical frame
- B. Helical displacements
- C. The radial energy density
- D. The energy density of a helical displacement
- E. The average over the angles
- F. The energy of the displacement

## iv. References

* W. A. Newcomb, Hydromagnetic stability of a diffuse linear pinch. [ref: newcomb_1960]
* J. P. Freidberg, Ideal MHD. [ref: freidberg_2014]
-/

@[expose] public section

namespace Plasma

open FluidDynamics

open Electromagnetism InnerProductSpace Matrix MeasureTheory Space Topology
open Real (sin cos)

/-!

## A. Vectors in the cylindrical frame

-/

/-- The vector with the radial, azimuthal and axial components `x`, `y` and `z` at the azimuth
`φ`. -/
noncomputable def cylindricalVector (φ x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • radialUnit φ + y • azimuthalUnit φ + z • axialUnit

/-- The inner product in the cylindrical frame. -/
lemma inner_cylindricalVector (φ x y z x' y' z' : ℝ) :
    ⟪cylindricalVector φ x y z, cylindricalVector φ x' y' z'⟫_ℝ = x * x' + y * y' + z * z' := by
  have h := Real.sin_sq_add_cos_sq φ
  simp only [cylindricalVector, inner_eq_three, radialUnit, azimuthalUnit, axialUnit,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val]
  linear_combination (x * x' + y * y') * h

/-- The cross product in the cylindrical frame. -/
lemma cylindricalVector_cross (φ x y z x' y' z' : ℝ) :
    cylindricalVector φ x y z ⨯ₑ₃ cylindricalVector φ x' y' z' =
      cylindricalVector φ (y * z' - z * y') (z * x' - x * z') (x * y' - y * x') := by
  have h := Real.sin_sq_add_cos_sq φ
  apply ext_three <;>
  simp only [cross_apply_zero, cross_apply_one, cross_apply_two, cylindricalVector, radialUnit,
    azimuthalUnit, axialUnit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val]
  · ring
  · ring
  · linear_combination (x * y' - y * x') * h

/-- The components of a vector in the cylindrical frame. -/
private lemma components_cylindricalVector {v : Space → EuclideanSpace ℝ (Fin 3)}
    {R φ Z x y z : ℝ} (h : v (cylindricalPoint R φ Z) = cylindricalVector φ x y z) :
    radialComponent v R φ Z = x ∧ azimuthalComponent v R φ Z = y ∧ axialComponent v R φ Z = z := by
  have e1 : radialUnit φ = cylindricalVector φ 1 0 0 := by simp [cylindricalVector]
  have e2 : azimuthalUnit φ = cylindricalVector φ 0 1 0 := by simp [cylindricalVector]
  have e3 : axialUnit = cylindricalVector φ 0 0 1 := by simp [cylindricalVector]
  refine ⟨?_, ?_, ?_⟩
  · rw [radialComponent, h, e1, inner_cylindricalVector]
    ring
  · rw [azimuthalComponent, h, e2, inner_cylindricalVector]
    ring
  · rw [axialComponent, h, e3, inner_cylindricalVector]
    ring

/-!

## B. Helical displacements

-/

/-- The displacement `ξ` has the radial component `u(r) cos (m θ + k z)`, the azimuthal component
`v(r) sin (m θ + k z)` and the axial component `w(r) sin (m θ + k z)`. -/
def IsHelicalDisplacement (ξ : Space → EuclideanSpace ℝ (Fin 3)) (m k : ℝ) (u v w : ℝ → ℝ) :
    Prop :=
  ∀ R φ Z, 0 < R → ξ (cylindricalPoint R φ Z) = cylindricalVector φ (u R * cos (m * φ + k * Z))
    (v R * sin (m * φ + k * Z)) (w R * sin (m * φ + k * Z))

/-- The derivatives of `sin (m φ + k Z)` and `cos (m φ + k Z)`. -/
private lemma hasDerivAt_phase_sin_cos (m k φ Z : ℝ) :
    (HasDerivAt (fun φ => sin (m * φ + k * Z)) (m * cos (m * φ + k * Z)) φ ∧
      HasDerivAt (fun φ => cos (m * φ + k * Z)) (-(m * sin (m * φ + k * Z))) φ) ∧
    (HasDerivAt (fun Z => sin (m * φ + k * Z)) (k * cos (m * φ + k * Z)) Z ∧
      HasDerivAt (fun Z => cos (m * φ + k * Z)) (-(k * sin (m * φ + k * Z))) Z) := by
  have h1 := ((hasDerivAt_id' φ).const_mul m).add_const (k * Z)
  have h2 := ((hasDerivAt_id' Z).const_mul k).const_add (m * φ)
  exact ⟨⟨h1.sin.congr_deriv (by ring), h1.cos.congr_deriv (by ring)⟩,
    ⟨h2.sin.congr_deriv (by ring), h2.cos.congr_deriv (by ring)⟩⟩

namespace IsHelicalDisplacement

variable {B ξ : Space → EuclideanSpace ℝ (Fin 3)} {m k : ℝ} {u v w bθ bz : ℝ → ℝ} {R : ℝ}

/-- The divergence of a helical displacement is
`(u' + u / r + m v / r + k w) cos (m θ + k z)`. -/
lemma div_eq (h : IsHelicalDisplacement ξ m k u v w) (hR : 0 < R) (φ Z : ℝ)
    (hξ : Differentiable ℝ ξ) {u' : ℝ} (hu : HasDerivAt u u' R) :
    (∇ ⬝ ξ) (cylindricalPoint R φ Z) =
      (u' + u R / R + m * v R / R + k * w R) * cos (m * φ + k * Z) := by
  have hc (r : ℝ) (hr : 0 < r) (φ Z : ℝ) := components_cylindricalVector (h r φ Z hr)
  have h1 : (fun r => radialComponent ξ r φ Z) =ᶠ[𝓝 R] fun r => u r * cos (m * φ + k * Z) :=
    (lt_mem_nhds hR).mono fun r hr => (hc r hr φ Z).1
  obtain ⟨⟨d1, -⟩, ⟨d3, -⟩⟩ := hasDerivAt_phase_sin_cos m k φ Z
  rw [div_cylindrical hR.ne' (hξ _), h1.deriv_eq, (hu.mul_const _).deriv]
  simp only [fun φ Z => (hc R hR φ Z).1, fun φ Z => (hc R hR φ Z).2.1,
    fun φ Z => (hc R hR φ Z).2.2]
  rw [(d1.const_mul (v R)).deriv, (d3.const_mul (w R)).deriv]
  field_simp

/-- The change `Q = ∇ ⨯ (ξ ⨯ B)` of the magnetic field by a helical displacement. Its radial
component is `-F u sin (m θ + k z)`. -/
lemma displacementField_eq (h : IsHelicalDisplacement ξ m k u v w) (hB : IsCylindricalField B bθ bz)
    (hR : 0 < R) (φ Z : ℝ) (hξ : Differentiable ℝ ξ) (hBd : Differentiable ℝ B) {u' bθ' bz' : ℝ}
    (hu : HasDerivAt u u' R) (hbθ : HasDerivAt bθ bθ' R) (hbz : HasDerivAt bz bz' R) :
    displacementField B ξ (cylindricalPoint R φ Z) = cylindricalVector φ
      (-((k * bz R + m * bθ R / R) * u R) * sin (m * φ + k * Z))
      ((k * (v R * bz R - w R * bθ R) - (u' * bθ R + u R * bθ')) * cos (m * φ + k * Z))
      (-(u' * bz R + u R * bz' + u R * bz R / R + m * (v R * bz R - w R * bθ R) / R) *
        cos (m * φ + k * Z)) := by
  have hV (r : ℝ) (hr : 0 < r) (φ Z : ℝ) := components_cylindricalVector
    (v := fun x => ξ x ⨯ₑ₃ B x) (R := r) (φ := φ) (Z := Z)
    (x := (v r * bz r - w r * bθ r) * sin (m * φ + k * Z))
    (y := -(u r * bz r) * cos (m * φ + k * Z)) (z := u r * bθ r * cos (m * φ + k * Z)) (by
      have hb : B (cylindricalPoint r φ Z) = cylindricalVector φ 0 (bθ r) (bz r) := by
        rw [hB r φ Z hr, cylindricalVector, zero_smul, zero_add]
      simp only [h r φ Z hr, hb, cylindricalVector_cross]
      congr 1 <;> ring)
  have hd : Differentiable ℝ fun x => ξ x ⨯ₑ₃ B x := by
    have hξi (i : Fin 3) : Differentiable ℝ fun x => ξ x i := differentiable_euclidean.mp hξ i
    have hBi (i : Fin 3) : Differentiable ℝ fun x => B x i := differentiable_euclidean.mp hBd i
    have hc (i j : Fin 3) : Differentiable ℝ fun x => ξ x i * B x j - ξ x j * B x i :=
      ((hξi i).fun_mul (hBi j)).fun_sub ((hξi j).fun_mul (hBi i))
    refine differentiable_euclidean.mpr fun i => ?_
    fin_cases i
    · simpa only [Fin.zero_eta, cross_apply_zero] using hc 1 2
    · simpa only [Fin.mk_one, cross_apply_one] using hc 2 0
    · simpa only [Fin.reduceFinMk, cross_apply_two] using hc 0 1
  have e1 : (fun r => axialComponent (fun x => ξ x ⨯ₑ₃ B x) r φ Z) =ᶠ[𝓝 R]
      fun r => u r * bθ r * cos (m * φ + k * Z) :=
    (lt_mem_nhds hR).mono fun r hr => (hV r hr φ Z).2.2
  have e2 : (fun r => azimuthalComponent (fun x => ξ x ⨯ₑ₃ B x) r φ Z) =ᶠ[𝓝 R]
      fun r => -(u r * bz r) * cos (m * φ + k * Z) :=
    (lt_mem_nhds hR).mono fun r hr => (hV r hr φ Z).2.1
  obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩⟩ := hasDerivAt_phase_sin_cos m k φ Z
  rw [displacementField, curl_cylindrical hR.ne' (hd _), e1.deriv_eq, e2.deriv_eq,
    ((hu.fun_mul hbθ).mul_const _).deriv, ((hu.fun_mul hbz).fun_neg.mul_const _).deriv]
  simp only [fun φ Z => (hV R hR φ Z).1, fun φ Z => (hV R hR φ Z).2.1,
    fun φ Z => (hV R hR φ Z).2.2]
  rw [(d1.const_mul (v R * bz R - w R * bθ R)).deriv, (d2.const_mul (u R * bθ R)).deriv,
    (d3.const_mul (v R * bz R - w R * bθ R)).deriv, (d4.const_mul (-(u R * bz R))).deriv,
    cylindricalVector]
  congr 2
  · congr 1
    field_simp
    ring
  · congr 1
    ring
  · field_simp
    ring

end IsHelicalDisplacement

/-!

## C. The radial energy density

-/

namespace ScrewPinch

variable (P : ScrewPinch) (k m : ℝ)

/-- The coefficient `h = (k² r² B_z² - m² B_θ²) / (k² r² + m²)` of the boundary term in the energy
of a displacement. -/
noncomputable def newcombH (r : ℝ) : ℝ :=
  (k ^ 2 * r ^ 2 * P.Bz r ^ 2 - m ^ 2 * P.Bθ r ^ 2) / (k ^ 2 * r ^ 2 + m ^ 2)

/-- The derivative of the coefficient `h`, with the derivatives `bθ'` and `bz'` of the magnetic
field. -/
noncomputable def newcombHDeriv (bθ' bz' : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((2 * k ^ 2 * r * P.Bz r ^ 2 + 2 * k ^ 2 * r ^ 2 * P.Bz r * bz' r -
      2 * m ^ 2 * P.Bθ r * bθ' r) * (k ^ 2 * r ^ 2 + m ^ 2) -
    (k ^ 2 * r ^ 2 * P.Bz r ^ 2 - m ^ 2 * P.Bθ r ^ 2) * (2 * k ^ 2 * r)) /
      (k ^ 2 * r ^ 2 + m ^ 2) ^ 2

/-- The part of the energy density that depends on the component `η = v B_z - w B_θ` of the
displacement in the surface and perpendicular to the magnetic field. It is a square. -/
noncomputable def surfaceEnergy (u u' v w : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((k ^ 2 * r ^ 2 + m ^ 2) * (v r * P.Bz r - w r * P.Bθ r) +
    r * u' r * (m * P.Bz r - k * r * P.Bθ r) + u r * (m * P.Bz r + k * r * P.Bθ r)) ^ 2 /
      (r * (k ^ 2 * r ^ 2 + m ^ 2))

variable {P k m}

/-- The function `newcombHDeriv` is the derivative of `h`. -/
lemma hasDerivAt_newcombH {bθ' bz' : ℝ → ℝ} {r : ℝ} (hN : k ^ 2 * r ^ 2 + m ^ 2 ≠ 0)
    (hθ : HasDerivAt P.Bθ (bθ' r) r) (hz : HasDerivAt P.Bz (bz' r) r) :
    HasDerivAt (P.newcombH k m) (P.newcombHDeriv k m bθ' bz' r) r := by
  have h2 := (hasDerivAt_pow 2 r).const_mul (k ^ 2)
  refine (((h2.fun_mul (hz.fun_pow 2)).fun_sub ((hθ.fun_pow 2).const_mul (m ^ 2))).fun_div
    (h2.add_const (m ^ 2)) hN).congr_deriv ?_
  rw [newcombHDeriv]
  push_cast
  ring

/-- The sum of the coefficients of `cos²` and `sin²` in the energy density of a helical
displacement, multiplied by `μ₀ r`. The balance of forces `hbal` determines the pressure
gradient. The sum is the integrand of Newcomb's energy, plus the derivative of `h u²`, plus a
square. The numbers `x`, `x'`, `v` and `w` stand for `u`, `u'` and the two other components. -/
private lemma radial_identity {b c b' c' q r x x' v w N : ℝ} (hr : r ≠ 0) (hN0 : N ≠ 0)
    (hN : N = k ^ 2 * r ^ 2 + m ^ 2) (hbal : q = -(c * c' + b * b' + b ^ 2 / r)) :
    r * (((k * c + m * b / r) * x) ^ 2 + (k * (v * c - w * b) - (x' * b + x * b')) ^ 2 +
      (x' * c + x * c' + x * c / r + m * (v * c - w * b) / r) ^ 2 -
      x * (c' * (x' * c + x * c' + x * c / r + m * (v * c - w * b) / r) -
        (b' + b / r) * (k * (v * c - w * b) - (x' * b + x * b'))) +
      (k * c + m * b / r) * x * (v * (b' + b / r) + w * c') +
      x * q * (x' + x / r + m * v / r + k * w)) =
    r ^ 3 * (k * c + m * b / r) ^ 2 / N * x' ^ 2 +
      (2 * k ^ 2 * r ^ 2 * q / N + (N - 1) / N * r * (k * c + m * b / r) ^ 2 +
        2 * k ^ 2 * r ^ 3 / N ^ 2 * (k * c - m * b / r) * (k * c + m * b / r)) * x ^ 2 +
      (((2 * k ^ 2 * r * c ^ 2 + 2 * k ^ 2 * r ^ 2 * c * c' - 2 * m ^ 2 * b * b') * N -
        (k ^ 2 * r ^ 2 * c ^ 2 - m ^ 2 * b ^ 2) * (2 * k ^ 2 * r)) / N ^ 2 * x ^ 2 +
        (k ^ 2 * r ^ 2 * c ^ 2 - m ^ 2 * b ^ 2) / N * (2 * x * x')) +
      (N * (v * c - w * b) + r * x' * (m * c - k * r * b) + x * (m * c + k * r * b)) ^ 2 /
        (r * N) := by
  subst hbal
  field_simp
  rw [hN]
  ring

/-- The sum `N = k² r² + m²` is positive away from the axis if the wave vector is not zero. -/
private lemma wave_pos {r : ℝ} (hr : 0 < r) (hmk : m ≠ 0 ∨ k ≠ 0) : 0 < k ^ 2 * r ^ 2 + m ^ 2 := by
  rcases hmk with h | h <;> positivity

/-- The square in the energy is nonnegative. -/
lemma surfaceEnergy_nonneg (u u' v w : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ P.surfaceEnergy k m u u' v w r := by
  unfold surfaceEnergy
  positivity

/-- The component `η = v B_z - w B_θ` for which the square in the energy vanishes. -/
noncomputable def minimizingSurface (P : ScrewPinch) (k m : ℝ) (u u' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(r * u' r * (m * P.Bz r - k * r * P.Bθ r) + u r * (m * P.Bz r + k * r * P.Bθ r)) /
    (k ^ 2 * r ^ 2 + m ^ 2)

/-- The azimuthal component of the displacement with the least energy for the radial component
`u`. -/
noncomputable def minimizingAzimuthal (P : ScrewPinch) (k m : ℝ) (u u' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (k * P.minimizingSurface k m u u' r - P.Bθ r * (u' r + u r / r)) / P.waveVectorDotField k m r

/-- The axial component of the displacement with the least energy for the radial component `u`. -/
noncomputable def minimizingAxial (P : ScrewPinch) (k m : ℝ) (u u' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(P.Bz r * (u' r + u r / r) + m * P.minimizingSurface k m u u' r / r) / P.waveVectorDotField k m r

/-- At a radius that is not resonant there are components `v` and `w` for which the square in the
energy and the divergence of the displacement both vanish. -/
lemma minimizing_components (u u' : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hmk : m ≠ 0 ∨ k ≠ 0)
    (hF : P.waveVectorDotField k m r ≠ 0) :
    P.surfaceEnergy k m u u' (P.minimizingAzimuthal k m u u') (P.minimizingAxial k m u u') r = 0 ∧
      u' r + u r / r + m * P.minimizingAzimuthal k m u u' r / r +
        k * P.minimizingAxial k m u u' r = 0 := by
  have hN := (wave_pos hr hmk).ne'
  have hr' := hr.ne'
  have hFd : P.waveVectorDotField k m r * r = k * P.Bz r * r + m * P.Bθ r := by
    rw [waveVectorDotField]
    field_simp
  have h1 : P.minimizingAzimuthal k m u u' r * P.Bz r - P.minimizingAxial k m u u' r * P.Bθ r =
      P.minimizingSurface k m u u' r := by
    rw [minimizingAzimuthal, minimizingAxial]
    field_simp
    linear_combination -(P.minimizingSurface k m u u' r) * hFd
  constructor
  · rw [surfaceEnergy, h1, minimizingSurface, mul_div_cancel₀ _ hN]
    ring
  · rw [minimizingAzimuthal, minimizingAxial]
    field_simp
    linear_combination (r * u' r + u r) * hFd

end ScrewPinch

/-!

## D. The energy density of a helical displacement

-/

namespace IsHelicalDisplacement

variable {𝓕 : FreeSpace} {B J ξ : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ} {P : ScrewPinch}
  {m k γ : ℝ} {u u' v w bθ' bz' Pr : ℝ → ℝ} {R : ℝ}

/-- The energy density is the sum of a multiple of `cos²` and a multiple of `sin²` of the phase
`m θ + k z`. The sum of the two coefficients is given. -/
private lemma exists_energyDensity (h : IsHelicalDisplacement ξ m k u v w) (hP : P.μ₀ = 𝓕.μ₀)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hBc : IsCylindricalField B P.Bθ P.Bz)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hpc : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = Pr R) (hξ : Differentiable ℝ ξ)
    (hR : 0 < R) (hmk : m ≠ 0 ∨ k ≠ 0) (hPr : HasDerivAt Pr (P.p' R) R)
    (hu : HasDerivAt u (u' R) R) (hθ : HasDerivAt P.Bθ (bθ' R) R) (hz : HasDerivAt P.Bz (bz' R) R) :
    ∃ x y, (∀ φ Z, R * (fluidEnergyDensity 𝓕 B J p ξ (cylindricalPoint R φ Z) +
        γ * p (cylindricalPoint R φ Z) * (∇ ⬝ ξ) (cylindricalPoint R φ Z) ^ 2) =
          x * cos (m * φ + k * Z) ^ 2 + y * sin (m * φ + k * Z) ^ 2) ∧
      x + y = 𝓕.μ₀⁻¹ * ((P.newcombF k m R * u' R ^ 2 + P.newcombG k m R * u R ^ 2) +
        (P.newcombHDeriv k m bθ' bz' R * u R ^ 2 + P.newcombH k m R * (2 * u R * u' R)) +
        P.surfaceEnergy k m u u' v w R +
        𝓕.μ₀ * γ * (R * Pr R * (u' R + u R / R + m * v R / R + k * w R) ^ 2)) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hN := (ScrewPinch.wave_pos hR hmk).ne'
  have hR' := hR.ne'
  -- The balance of forces.
  have hbal : 𝓕.μ₀ * P.p' R =
      -(P.Bz R * bz' R + P.Bθ R * bθ' R + P.Bθ R ^ 2 / R) := by
    have h1 := hBc.pressure_balance heq hB hp hpc hR hθ.differentiableAt hz.differentiableAt
    have h2 := hPr.fun_add (((hθ.fun_pow 2).fun_add (hz.fun_pow 2)).div_const (2 * 𝓕.μ₀))
    have h3 := h2.unique h1
    push_cast at h3
    field_simp at h3 ⊢
    linear_combination h3
  have hJ (φ Z : ℝ) : J (cylindricalPoint R φ Z) = cylindricalVector φ 0 (-(𝓕.μ₀⁻¹ * bz' R))
      (𝓕.μ₀⁻¹ * (bθ' R + P.Bθ R / R)) := by
    have h1 : J (cylindricalPoint R φ Z) = 𝓕.μ₀⁻¹ • (∇ ⨯ B) (cylindricalPoint R φ Z) := by
      rw [heq.ampere, inv_smul_smul₀ hμ]
    rw [h1, hBc.curl_eq hR (hB _), hθ.deriv, hz.deriv, cylindricalVector]
    module
  have hgrad (φ Z : ℝ) : (∇ p) (cylindricalPoint R φ Z) = cylindricalVector φ (P.p' R) 0 0 := by
    have h1 : (fun r => p (cylindricalPoint r φ Z)) =ᶠ[𝓝 R] Pr :=
      (lt_mem_nhds hR).mono fun r hr => hpc r φ Z hr
    rw [grad_cylindrical hR' (hp _), h1.deriv_eq, hPr.deriv]
    simp [fun φ Z => hpc R φ Z hR, cylindricalVector]
  set F := k * P.Bz R + m * P.Bθ R / R with hF
  set η := v R * P.Bz R - w R * P.Bθ R with hη
  set D := u' R + u R / R + m * v R / R + k * w R with hD
  set Q₂ := k * η - (u' R * P.Bθ R + u R * bθ' R) with hQ₂
  set Q₃ := u' R * P.Bz R + u R * bz' R + u R * P.Bz R / R + m * η / R with hQ₃
  refine ⟨R * (𝓕.μ₀⁻¹ * (Q₂ ^ 2 + Q₃ ^ 2 - u R * (bz' R * Q₃ - (bθ' R + P.Bθ R / R) * Q₂) +
      u R * (𝓕.μ₀ * P.p' R) * D) + γ * Pr R * D ^ 2),
    R * (𝓕.μ₀⁻¹ * ((F * u R) ^ 2 + F * u R * (v R * (bθ' R + P.Bθ R / R) + w R * bz' R))),
    fun φ Z => ?_, ?_⟩
  · rw [fluidEnergyDensity, h.displacementField_eq hBc hR φ Z hξ hB hu hθ hz,
      h.div_eq hR φ Z hξ hu, hJ, hgrad, h R φ Z hR, cylindricalVector_cross,
      inner_cylindricalVector, inner_cylindricalVector, inner_cylindricalVector, hpc R φ Z hR]
    simp only [hQ₂, hQ₃, hη, hF, hD]
    field_simp
    ring
  · have h1 := ScrewPinch.radial_identity (k := k) (m := m) (b := P.Bθ R) (c := P.Bz R)
      (b' := bθ' R) (c' := bz' R) (q := 𝓕.μ₀ * P.p' R) (x := u R) (x' := u' R) (v := v R) (w := w R)
      hR' hN rfl hbal
    rw [ScrewPinch.newcombF, ScrewPinch.newcombG, ScrewPinch.newcombH, ScrewPinch.newcombHDeriv,
      ScrewPinch.surfaceEnergy, ScrewPinch.waveVectorDotField, hP]
    have h2 : ∀ {s t : ℝ}, s = t → 𝓕.μ₀⁻¹ * s = 𝓕.μ₀⁻¹ * t := fun h => by rw [h]
    have h3 := h2 h1
    have h4 : 𝓕.μ₀⁻¹ * (𝓕.μ₀ * γ * (R * Pr R * D ^ 2)) = γ * (R * Pr R * D ^ 2) := by
      field_simp
    simp only [hD, hQ₂, hQ₃, hη, hF] at h3 h4 ⊢
    linear_combination h3 - h4

/-!

## E. The average over the angles

-/

/-- The integral of `x cos² + y sin²` of the phase `m θ + k z` over the azimuth and a period along
the axis. -/
private lemma integral_phase {M n : ℤ} {L : ℝ} (hL : k * L = 2 * Real.pi * n)
    (hmk : (M : ℝ) ≠ 0 ∨ k ≠ 0) (x y : ℝ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ Z in (0 : ℝ)..L,
      (x * cos (M * φ + k * Z) ^ 2 + y * sin (M * φ + k * Z) ^ 2) = Real.pi * L * (x + y) := by
  have h1 (φ Z : ℝ) : x * cos (M * φ + k * Z) ^ 2 + y * sin (M * φ + k * Z) ^ 2 =
      (x + y) / 2 + (x - y) / 2 * cos (2 * M * φ + 2 * k * Z) := by
    have h2 : 2 * M * φ + 2 * k * Z = 2 * (M * φ + k * Z) := by ring
    rw [h2, Real.cos_two_mul]
    linear_combination y * Real.sin_sq_add_cos_sq (M * φ + k * Z)
  have hc (φ : ℝ) : Continuous fun Z => cos (2 * M * φ + 2 * k * Z) := by fun_prop
  have h3 (φ : ℝ) : ∫ Z in (0 : ℝ)..L,
      (x * cos (M * φ + k * Z) ^ 2 + y * sin (M * φ + k * Z) ^ 2) =
        (x + y) / 2 * L + (x - y) / 2 * ∫ Z in (0 : ℝ)..L, cos (2 * M * φ + 2 * k * Z) := by
    simp only [h1]
    rw [intervalIntegral.integral_add (by simp) (((hc φ).const_mul _).intervalIntegrable 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have h4 : ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ Z in (0 : ℝ)..L, cos (2 * M * φ + 2 * k * Z) = 0 := by
    by_cases hk : k = 0
    · have hM : (2 * M : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (hmk.resolve_right (not_not.mpr hk))
      simp only [hk, mul_zero, zero_mul, add_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hM,
        integral_cos]
      have h5 : sin (2 * M * (2 * Real.pi)) = 0 := by
        have h6 := Real.sin_int_mul_pi (4 * M)
        push_cast at h6
        rw [← h6]
        congr 1
        ring
      simp [h5]
    · have hk2 : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
      have h5 (φ : ℝ) : ∫ Z in (0 : ℝ)..L, cos (2 * M * φ + 2 * k * Z) = 0 := by
        rw [intervalIntegral.integral_comp_add_mul _ hk2, integral_cos]
        have h6 : 2 * M * φ + 2 * k * L = 2 * M * φ + (2 * n : ℤ) * (2 * Real.pi) := by
          push_cast
          linear_combination 2 * hL
        rw [h6, Real.sin_add_int_mul_two_pi]
        simp
      simp [h5]
  have hcc : Continuous fun φ : ℝ => ∫ Z in (0 : ℝ)..L, cos (2 * M * φ + 2 * k * Z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 L
  simp only [h3]
  rw [intervalIntegral.integral_add (by simp) ((hcc.const_mul _).intervalIntegrable 0 _),
    intervalIntegral.integral_const_mul ((x - y) / 2), h4, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

end IsHelicalDisplacement

/-!

## F. The energy of the displacement

-/

/-- The potential energy of a displacement in the cylindrical shell `a < r < b` with the length
`L`. It is half the integral of the energy density of ideal magnetohydrodynamics. -/
noncomputable def shellEnergy (𝓕 : FreeSpace) (γ : ℝ) (B J : Space → EuclideanSpace ℝ (Fin 3))
    (p : Space → ℝ) (ξ : Space → EuclideanSpace ℝ (Fin 3)) (a b L : ℝ) : ℝ :=
  1 / 2 * ∫ r in a..b, ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ Z in (0 : ℝ)..L,
    r * (fluidEnergyDensity 𝓕 B J p ξ (cylindricalPoint r φ Z) +
      γ * p (cylindricalPoint r φ Z) * (∇ ⬝ ξ) (cylindricalPoint r φ Z) ^ 2)

namespace IsHelicalDisplacement

variable {𝓕 : FreeSpace} {B J ξ : Space → EuclideanSpace ℝ (Fin 3)} {p : Space → ℝ} {P : ScrewPinch}
  {k γ : ℝ} {M n : ℤ} {u u' v w bθ' bz' Pr : ℝ → ℝ} {a b L : ℝ}

/-- The term `H u²` of the energy density of a screw pinch is differentiable in the radius. Its
derivative is the part of the energy density that gives a contribution only at the two radii. -/
private lemma hasDerivAt_newcombH_mul_sq {m r : ℝ} (hN : k ^ 2 * r ^ 2 + m ^ 2 ≠ 0)
    (hθ : HasDerivAt P.Bθ (bθ' r) r) (hz : HasDerivAt P.Bz (bz' r) r)
    (hu : HasDerivAt u (u' r) r) :
    HasDerivAt (fun r => P.newcombH k m r * u r ^ 2)
      (P.newcombHDeriv k m bθ' bz' r * u r ^ 2 + P.newcombH k m r * (2 * u r * u' r)) r := by
  refine ((P.hasDerivAt_newcombH hN hθ hz).fun_mul (hu.fun_pow 2)).congr_deriv ?_
  push_cast
  ring

/-- The integral of the energy density of a helical displacement over the two angles at a fixed
radius, as a sum of Newcomb's energy density, a derivative in the radius, a square and the
compression of the plasma. -/
private lemma integral_angles_energyDensity (h : IsHelicalDisplacement ξ M k u v w)
    (hP : P.μ₀ = 𝓕.μ₀) (heq : IsStaticEquilibrium 𝓕 B J p) (hBc : IsCylindricalField B P.Bθ P.Bz)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hpc : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = Pr R) (hξ : Differentiable ℝ ξ)
    (hmk : (M : ℝ) ≠ 0 ∨ k ≠ 0) (hL : k * L = 2 * Real.pi * n) {r : ℝ} (hr : 0 < r)
    (hPr : HasDerivAt Pr (P.p' r) r) (hu : HasDerivAt u (u' r) r)
    (hθ : HasDerivAt P.Bθ (bθ' r) r) (hz : HasDerivAt P.Bz (bz' r) r) :
    (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ Z in (0 : ℝ)..L,
      r * (fluidEnergyDensity 𝓕 B J p ξ (cylindricalPoint r φ Z) +
        γ * p (cylindricalPoint r φ Z) * (∇ ⬝ ξ) (cylindricalPoint r φ Z) ^ 2)) =
      Real.pi * L * 𝓕.μ₀⁻¹ * ((P.newcombF k M r * u' r ^ 2 + P.newcombG k M r * u r ^ 2) +
        (P.newcombHDeriv k M bθ' bz' r * u r ^ 2 + P.newcombH k M r * (2 * u r * u' r)) +
        P.surfaceEnergy k M u u' v w r +
        𝓕.μ₀ * γ * (r * Pr r * (u' r + u r / r + M * v r / r + k * w r) ^ 2)) := by
  obtain ⟨x, y, h2, h3⟩ := h.exists_energyDensity (γ := γ) hP heq hBc hB hp hpc hξ hr hmk
    hPr hu hθ hz
  simp only [h2]
  rw [integral_phase hL hmk, h3]
  ring

/-- The potential energy of a helical displacement in a cylindrical shell. It is the sum of
Newcomb's energy, a term at the two radii, and the integrals of a square and of the compression of
the plasma. -/
lemma integral_energyDensity_eq (h : IsHelicalDisplacement ξ M k u v w) (hP : P.μ₀ = 𝓕.μ₀)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hBc : IsCylindricalField B P.Bθ P.Bz)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hpc : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = Pr R) (hξ : Differentiable ℝ ξ)
    (hmk : (M : ℝ) ≠ 0 ∨ k ≠ 0) (hL : k * L = 2 * Real.pi * n) (ha : 0 < a) (hab : a ≤ b)
    (hPr : ∀ r ∈ Set.Icc a b, HasDerivAt Pr (P.p' r) r)
    (hθ : ∀ r ∈ Set.Icc a b, HasDerivAt P.Bθ (bθ' r) r)
    (hz : ∀ r ∈ Set.Icc a b, HasDerivAt P.Bz (bz' r) r)
    (hθ' : ContinuousOn bθ' (Set.Icc a b)) (hz' : ContinuousOn bz' (Set.Icc a b))
    (hu : ∀ r ∈ Set.Icc a b, HasDerivAt u (u' r) r) (hu' : ContinuousOn u' (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) (hw : ContinuousOn w (Set.Icc a b)) :
    shellEnergy 𝓕 γ B J p ξ a b L = Real.pi * L / (2 * 𝓕.μ₀) *
      (radialEnergy (P.newcombF k M) (P.newcombG k M) u u' a b +
        (P.newcombH k M b * u b ^ 2 - P.newcombH k M a * u a ^ 2) +
        (∫ r in a..b, P.surfaceEnergy k M u u' v w r) +
        𝓕.μ₀ * γ * ∫ r in a..b, r * Pr r * (u' r + u r / r + M * v r / r + k * w r) ^ 2) := by
  have hμ := 𝓕.μ₀_ne_zero
  have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hpos {r : ℝ} (hr : r ∈ Set.Icc a b) : 0 < r := ha.trans_le hr.1
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr => hpos hr
  have hr0 : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (hpos hr).ne'
  have hN : ∀ r ∈ Set.Icc a b, k ^ 2 * r ^ 2 + (M : ℝ) ^ 2 ≠ 0 := fun r hr => by
    have := hpos hr
    rcases hmk with h | h <;> positivity
  have hN2 : ∀ r ∈ Set.Icc a b, (k ^ 2 * r ^ 2 + (M : ℝ) ^ 2) ^ 2 ≠ 0 := fun r hr =>
    pow_ne_zero 2 (hN r hr)
  have hrN : ∀ r ∈ Set.Icc a b, r * (k ^ 2 * r ^ 2 + (M : ℝ) ^ 2) ≠ 0 := fun r hr =>
    mul_ne_zero (hr0 r hr) (hN r hr)
  have cθ := P.continuousOn_Bθ.mono hsub
  have cz := P.continuousOn_Bz.mono hsub
  have cp := P.continuousOn_p'.mono hsub
  have cu : ContinuousOn u (Set.Icc a b) := fun r hr => (hu r hr).continuousAt.continuousWithinAt
  have cPr : ContinuousOn Pr (Set.Icc a b) := fun r hr =>
    (hPr r hr).continuousAt.continuousWithinAt
  have cF : ContinuousOn (P.waveVectorDotField k M) (Set.Icc a b) := by
    unfold ScrewPinch.waveVectorDotField
    fun_prop (disch := assumption)
  have i1 : IntervalIntegrable (fun r => P.newcombF k M r * u' r ^ 2 + P.newcombG k M r * u r ^ 2)
      volume a b := by
    refine ContinuousOn.intervalIntegrable (hIcc ▸ ?_)
    unfold ScrewPinch.newcombF ScrewPinch.newcombG
    fun_prop (disch := assumption)
  have i2 : IntervalIntegrable (fun r => P.newcombHDeriv k M bθ' bz' r * u r ^ 2 +
      P.newcombH k M r * (2 * u r * u' r)) volume a b := by
    refine ContinuousOn.intervalIntegrable (hIcc ▸ ?_)
    unfold ScrewPinch.newcombH ScrewPinch.newcombHDeriv
    fun_prop (disch := assumption)
  have i3 : IntervalIntegrable (P.surfaceEnergy k M u u' v w) volume a b := by
    refine ContinuousOn.intervalIntegrable (hIcc ▸ ?_)
    unfold ScrewPinch.surfaceEnergy
    fun_prop (disch := assumption)
  have i4 : IntervalIntegrable
      (fun r => r * Pr r * (u' r + u r / r + M * v r / r + k * w r) ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable (hIcc ▸ ?_)
    fun_prop (disch := assumption)
  have hI {r : ℝ} (hr : r ∈ Set.uIcc a b) : r ∈ Set.Icc a b := hIcc ▸ hr
  have h1 := fun r (hr : r ∈ Set.uIcc a b) => h.integral_angles_energyDensity (γ := γ) hP heq hBc
    hB hp hpc hξ hmk hL (hpos (hI hr)) (hPr r (hI hr)) (hu r (hI hr)) (hθ r (hI hr)) (hz r (hI hr))
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr =>
    hasDerivAt_newcombH_mul_sq (hN r (hI hr)) (hθ r (hI hr)) (hz r (hI hr)) (hu r (hI hr))) i2
  rw [shellEnergy, intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((i1.add i2).add i3) (i4.const_mul _),
    intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, h4,
    intervalIntegral.integral_const_mul, radialEnergy]
  field_simp

/-- Newcomb's energy of the radial component is a lower bound of the potential energy of every
helical displacement whose radial component vanishes at the two radii. -/
lemma radialEnergy_le (h : IsHelicalDisplacement ξ M k u v w) (hP : P.μ₀ = 𝓕.μ₀)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hBc : IsCylindricalField B P.Bθ P.Bz)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hpc : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = Pr R) (hξ : Differentiable ℝ ξ)
    (hmk : (M : ℝ) ≠ 0 ∨ k ≠ 0) (hL : k * L = 2 * Real.pi * n) (hL0 : 0 ≤ L) (ha : 0 < a)
    (hab : a ≤ b)
    (hPr : ∀ r ∈ Set.Icc a b, HasDerivAt Pr (P.p' r) r)
    (hθ : ∀ r ∈ Set.Icc a b, HasDerivAt P.Bθ (bθ' r) r)
    (hz : ∀ r ∈ Set.Icc a b, HasDerivAt P.Bz (bz' r) r)
    (hθ' : ContinuousOn bθ' (Set.Icc a b)) (hz' : ContinuousOn bz' (Set.Icc a b))
    (hu : ∀ r ∈ Set.Icc a b, HasDerivAt u (u' r) r) (hu' : ContinuousOn u' (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) (hw : ContinuousOn w (Set.Icc a b))
    (hua : u a = 0) (hub : u b = 0) (hγ : 0 ≤ γ) (hp0 : ∀ r ∈ Set.Icc a b, 0 ≤ Pr r) :
    Real.pi * L / (2 * 𝓕.μ₀) * radialEnergy (P.newcombF k M) (P.newcombG k M) u u' a b ≤
      shellEnergy 𝓕 γ B J p ξ a b L := by
  have hμ : 0 < 𝓕.μ₀ := hP ▸ P.μ₀_pos
  rw [h.integral_energyDensity_eq hP heq hBc hB hp hpc hξ hmk hL ha hab hPr hθ hz hθ' hz' hu hu'
    hv hw, hua, hub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : 0 ≤ ∫ r in a..b, P.surfaceEnergy k M u u' v w r :=
    intervalIntegral.integral_nonneg hab fun r hr =>
      ScrewPinch.surfaceEnergy_nonneg u u' v w (ha.le.trans hr.1)
  have h2 : 0 ≤ ∫ r in a..b, r * Pr r * (u' r + u r / r + M * v r / r + k * w r) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun r hr =>
      mul_nonneg (mul_nonneg (ha.le.trans hr.1) (hp0 r hr)) (sq_nonneg _)
  have h3 := mul_nonneg (mul_nonneg hμ.le hγ) h2
  linarith

/-- The lower bound is attained. If no radius of the shell is resonant and the components `v` and
`w` are the minimizing ones, the potential energy is equal to Newcomb's energy. -/
lemma shellEnergy_eq_radialEnergy
    (h : IsHelicalDisplacement ξ M k u (P.minimizingAzimuthal k M u u')
      (P.minimizingAxial k M u u'))
    (hP : P.μ₀ = 𝓕.μ₀)
    (heq : IsStaticEquilibrium 𝓕 B J p) (hBc : IsCylindricalField B P.Bθ P.Bz)
    (hB : Differentiable ℝ B) (hp : Differentiable ℝ p)
    (hpc : ∀ R φ Z, 0 < R → p (cylindricalPoint R φ Z) = Pr R) (hξ : Differentiable ℝ ξ)
    (hmk : (M : ℝ) ≠ 0 ∨ k ≠ 0) (hL : k * L = 2 * Real.pi * n) (ha : 0 < a) (hab : a ≤ b)
    (hPr : ∀ r ∈ Set.Icc a b, HasDerivAt Pr (P.p' r) r)
    (hθ : ∀ r ∈ Set.Icc a b, HasDerivAt P.Bθ (bθ' r) r)
    (hz : ∀ r ∈ Set.Icc a b, HasDerivAt P.Bz (bz' r) r)
    (hθ' : ContinuousOn bθ' (Set.Icc a b)) (hz' : ContinuousOn bz' (Set.Icc a b))
    (hu : ∀ r ∈ Set.Icc a b, HasDerivAt u (u' r) r) (hu' : ContinuousOn u' (Set.Icc a b))
    (hF : ∀ r ∈ Set.Icc a b, P.waveVectorDotField k M r ≠ 0) (hua : u a = 0) (hub : u b = 0) :
    shellEnergy 𝓕 γ B J p ξ a b L =
      Real.pi * L / (2 * 𝓕.μ₀) * radialEnergy (P.newcombF k M) (P.newcombG k M) u u' a b := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun r hr => ha.trans_le hr.1
  have hr0 : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => (ha.trans_le hr.1).ne'
  have hN : ∀ r ∈ Set.Icc a b, k ^ 2 * r ^ 2 + (M : ℝ) ^ 2 ≠ 0 := fun r hr =>
    (ScrewPinch.wave_pos (ha.trans_le hr.1) hmk).ne'
  have cθ := P.continuousOn_Bθ.mono hsub
  have cz := P.continuousOn_Bz.mono hsub
  have cu : ContinuousOn u (Set.Icc a b) := fun r hr => (hu r hr).continuousAt.continuousWithinAt
  have cF : ContinuousOn (P.waveVectorDotField k M) (Set.Icc a b) := by
    unfold ScrewPinch.waveVectorDotField
    fun_prop (disch := assumption)
  have cη : ContinuousOn (P.minimizingSurface k M u u') (Set.Icc a b) := by
    unfold ScrewPinch.minimizingSurface
    fun_prop (disch := assumption)
  have hv : ContinuousOn (P.minimizingAzimuthal k M u u') (Set.Icc a b) := by
    unfold ScrewPinch.minimizingAzimuthal
    fun_prop (disch := assumption)
  have hw : ContinuousOn (P.minimizingAxial k M u u') (Set.Icc a b) := by
    unfold ScrewPinch.minimizingAxial
    fun_prop (disch := assumption)
  have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have key {r : ℝ} (hr : r ∈ Set.uIcc a b) := P.minimizing_components u u'
    (ha.trans_le (hIcc ▸ hr).1) hmk (hF r (hIcc ▸ hr))
  have h1 : ∫ r in a..b, P.surfaceEnergy k M u u' (P.minimizingAzimuthal k M u u')
      (P.minimizingAxial k M u u') r = 0 := by
    rw [intervalIntegral.integral_congr fun r hr => (key hr).1]
    simp
  have h2 : ∫ r in a..b, r * Pr r * (u' r + u r / r + M * P.minimizingAzimuthal k M u u' r / r +
      k * P.minimizingAxial k M u u' r) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => by simp [(key hr).2]]
    simp
  rw [h.integral_energyDensity_eq hP heq hBc hB hp hpc hξ hmk hL ha hab hPr hθ hz hθ' hz' hu hu'
    hv hw, hua, hub, h1, h2]
  ring

end IsHelicalDisplacement

end Plasma
