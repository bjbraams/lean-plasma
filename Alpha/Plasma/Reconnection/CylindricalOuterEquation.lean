/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.Magnetohydrodynamics.Reduced
public import PhyslibAlpha.SpaceAndTime.Space.Cylindrical
/-!

# The outer equation of the tearing mode in a cylinder

The perturbed flux outside the resistive layer in a cylindrical column.

## i. Overview

A cylindrical column has the guide field `B₀` along the axis and the flux function `ψ₀(r)`. The
azimuthal field is `B_θ = -ψ₀'`. A tearing mode with the azimuthal mode number `m` and the axial
wave number `k` adds the flux function `ψ₁(r) cos (m θ + k z)`. It grows slowly in comparison with
the time of Alfvén waves. Outside a thin layer inertia and resistivity are negligible, and the
equation of motion of reduced magnetohydrodynamics is the balance of forces

`B₀ ∂_z Δ⊥ψ - [ψ, Δ⊥ψ] = 0`.

The terms of first order in the amplitude of the mode give the outer equation

`F (ψ₁'' + ψ₁' / r - m² ψ₁ / r²) + (m / r) W' ψ₁ = 0`,

where `F = k B₀ + m B_θ / r` is the component of the magnetic field along the wave vector,
multiplied by the wave number, and `W = ψ₀'' + ψ₀' / r` is the perpendicular Laplace operator of
`ψ₀`. The current density along the axis is `j = -W / μ₀`, so the equation has the form

`ψ₁'' + ψ₁' / r - m² ψ₁ / r² = (m μ₀ j' / (r F)) ψ₁`

away from the resonant surface `F = 0`, where it is singular. The flux function of the mode is not
smooth at this surface. All results below hold on an open set `S` of radii, which need not contain
the resonant radius. With the safety factor
`q = r B₀ / (R₀ B_θ)` and `k = -n / R₀` one has `F = (B₀ / R₀) (m / q - n)`.

## ii. Key results

- `Plasma.poissonBracket_cylindrical`, `Plasma.perpLaplacian_cylindrical` : The bracket and the
  Laplace operator in cylindrical coordinates.
- `Plasma.hasDerivAt_staticVorticityForce` : The force of first order in the amplitude.
- `Plasma.cylindricalOuterEquation_iff` : The balance of forces is the outer equation.
- `Plasma.cylindricalOuterEquation_iff_current` : The outer equation in terms of the current
  density.

## iii. Table of contents

- A. Cylindrical coordinates
- B. Functions with one angle
- C. The outer equation

## iv. References

* H. P. Furth, J. Killeen and M. N. Rosenbluth, Finite-resistivity instabilities of a sheet pinch.
  [ref: furth_killeen_rosenbluth_1963]
* J. Wesson, Tokamaks. [ref: wesson_2011]
-/

@[expose] public section

namespace Plasma

open Electromagnetism (FreeSpace)

open Space Topology
open Real (sin cos)

/-!

## A. Cylindrical coordinates

-/

variable {R φ Z : ℝ}

/-- The bracket in cylindrical coordinates is `(∂_r f ∂_θ g - ∂_θ f ∂_r g) / r`. -/
lemma poissonBracket_cylindrical {f g : Space → ℝ} (hR : R ≠ 0) {fr fθ gr gθ : ℝ}
    (hf : DifferentiableAt ℝ f (cylindricalPoint R φ Z))
    (hg : DifferentiableAt ℝ g (cylindricalPoint R φ Z))
    (hfr : HasDerivAt (fun R => f (cylindricalPoint R φ Z)) fr R)
    (hfθ : HasDerivAt (fun φ => f (cylindricalPoint R φ Z)) fθ φ)
    (hgr : HasDerivAt (fun R => g (cylindricalPoint R φ Z)) gr R)
    (hgθ : HasDerivAt (fun φ => g (cylindricalPoint R φ Z)) gθ φ) :
    poissonBracket f g (cylindricalPoint R φ Z) = (fr * gθ - fθ * gr) / R := by
  rw [hfr.unique (hasDerivAt_cylindricalPoint_radius hf),
    hfθ.unique (hasDerivAt_cylindricalPoint_azimuth hf),
    hgr.unique (hasDerivAt_cylindricalPoint_radius hg),
    hgθ.unique (hasDerivAt_cylindricalPoint_azimuth hg), poissonBracket, eq_div_iff hR]
  linear_combination (-(R * (∂[0] f (cylindricalPoint R φ Z) * ∂[1] g (cylindricalPoint R φ Z) -
    ∂[1] f (cylindricalPoint R φ Z) * ∂[0] g (cylindricalPoint R φ Z)))) *
      Real.sin_sq_add_cos_sq φ

/-- A partial derivative has one order of differentiability less. -/
private lemma contDiffAt_space_deriv {n : ℕ} {f : Space → ℝ} {x : Space}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (i : Fin 3) : ContDiffAt ℝ n (∂[i] f) x := by
  have h1 : ∂[i] f = fun x => fderiv ℝ f x (basis i) := funext fun x => Space.deriv_eq i f x
  rw [h1]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

/-- The perpendicular Laplace operator in cylindrical coordinates is
`∂_r² f + ∂_r f / r + ∂_θ² f / r²`. The functions `fr` and `fθ` are the first derivatives near the
point. -/
lemma perpLaplacian_cylindrical {f : Space → ℝ}
    (hf : ContDiffAt ℝ 2 f (cylindricalPoint R φ Z)) (hR : R ≠ 0)
    {fr fθ : ℝ → ℝ} {frr fθθ : ℝ}
    (hfr : ∀ᶠ R in 𝓝 R, HasDerivAt (fun R => f (cylindricalPoint R φ Z)) (fr R) R)
    (hfθ : ∀ᶠ φ in 𝓝 φ, HasDerivAt (fun φ => f (cylindricalPoint R φ Z)) (fθ φ) φ)
    (hfrr : HasDerivAt fr frr R) (hfθθ : HasDerivAt fθ fθθ φ) :
    perpLaplacian f (cylindricalPoint R φ Z) = frr + fr R / R + fθθ / R ^ 2 := by
  have hfd : ∀ᶠ x in 𝓝 (cylindricalPoint R φ Z), DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt two_ne_zero
  have hcR : ContinuousAt (fun R => cylindricalPoint R φ Z) R := by
    unfold cylindricalPoint
    fun_prop
  have hcφ : ContinuousAt (fun φ => cylindricalPoint R φ Z) φ := by
    unfold cylindricalPoint
    fun_prop
  have hd (i : Fin 3) : DifferentiableAt ℝ (∂[i] f) (cylindricalPoint R φ Z) :=
    (contDiffAt_space_deriv (n := 1) hf i).differentiableAt one_ne_zero
  have hmix : ∂[0] (∂[1] f) (cylindricalPoint R φ Z) = ∂[1] (∂[0] f) (cylindricalPoint R φ Z) := by
    have h2 (i j : Fin 3) : ∂[i] (∂[j] f) (cylindricalPoint R φ Z) =
        fderiv ℝ (fderiv ℝ f) (cylindricalPoint R φ Z) (basis i) (basis j) := by
      have h1 : ∂[j] f = fun x => fderiv ℝ f x (basis j) := funext fun x => Space.deriv_eq j f x
      have h3 : DifferentiableAt ℝ (fderiv ℝ f) (cylindricalPoint R φ Z) :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [h1, Space.deriv_eq, fderiv_clm_apply h3 (differentiableAt_const _)]
      simp
    rw [h2, h2, (hf.isSymmSndFDerivAt (by simp)).eq]
  have e1 : fr =ᶠ[𝓝 R] fun R => cos φ * ∂[0] f (cylindricalPoint R φ Z) +
      sin φ * ∂[1] f (cylindricalPoint R φ Z) :=
    (hfr.and (hcR.eventually hfd)).mono fun r hr =>
      hr.1.unique (hasDerivAt_cylindricalPoint_radius hr.2)
  have e2 : fθ =ᶠ[𝓝 φ] fun φ => R * (cos φ * ∂[1] f (cylindricalPoint R φ Z) -
      sin φ * ∂[0] f (cylindricalPoint R φ Z)) :=
    (hfθ.and (hcφ.eventually hfd)).mono fun φ hφ =>
      hφ.1.unique (hasDerivAt_cylindricalPoint_azimuth hφ.2)
  have d1 := (hfrr.congr_of_eventuallyEq e1.symm).unique
    (((hasDerivAt_cylindricalPoint_radius (hd 0)).const_mul (cos φ)).fun_add
      ((hasDerivAt_cylindricalPoint_radius (hd 1)).const_mul (sin φ)))
  have d2 := (hfθθ.congr_of_eventuallyEq e2.symm).unique ((((Real.hasDerivAt_cos φ).fun_mul
    (hasDerivAt_cylindricalPoint_azimuth (hd 1))).fun_sub ((Real.hasDerivAt_sin φ).fun_mul
      (hasDerivAt_cylindricalPoint_azimuth (hd 0)))).const_mul R)
  have d3 := e1.eq_of_nhds
  have h := Real.sin_sq_add_cos_sq φ
  rw [d1, d2, d3, perpLaplacian, hmix]
  field_simp
  linear_combination (-(R * (∂[0] (fun x => ∂[0] f x) (cylindricalPoint R φ Z) +
    ∂[1] (fun x => ∂[1] f x) (cylindricalPoint R φ Z)))) * h

/-!

## B. Functions with one angle

-/

/-- The function `f` is `a(r) cos (m θ + k z)` in cylindrical coordinates for the radii in `S`. -/
def IsHelicalFunctionOn (S : Set ℝ) (f : Space → ℝ) (m k : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ R φ Z, R ∈ S → f (cylindricalPoint R φ Z) = a R * cos (m * φ + k * Z)

namespace IsHelicalFunctionOn

variable {S : Set ℝ} {f : Space → ℝ} {m k : ℝ} {a a' a'' : ℝ → ℝ}

/-- The derivatives of a function `a(r) cos (m θ + k z)`. -/
lemma hasDerivAt (h : IsHelicalFunctionOn S f m k a) (hS : IsOpen S) (hR : R ∈ S) {d : ℝ}
    (ha : HasDerivAt a d R) (φ Z : ℝ) :
    HasDerivAt (fun R => f (cylindricalPoint R φ Z)) (d * cos (m * φ + k * Z)) R ∧
      HasDerivAt (fun φ => f (cylindricalPoint R φ Z)) (-(m * a R * sin (m * φ + k * Z))) φ ∧
      HasDerivAt (fun Z => f (cylindricalPoint R φ Z)) (-(k * a R * sin (m * φ + k * Z))) Z := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ha.mul_const _).congr_of_eventuallyEq
      ((hS.eventually_mem hR).mono fun r hr => h r φ Z hr)
  · rw [funext fun φ => h R φ Z hR]
    exact ((((hasDerivAt_id' φ).const_mul m).add_const (k * Z)).cos.const_mul (a R)).congr_deriv
      (by ring)
  · rw [funext fun Z => h R φ Z hR]
    exact ((((hasDerivAt_id' Z).const_mul k).const_add (m * φ)).cos.const_mul (a R)).congr_deriv
      (by ring)

/-- The perpendicular Laplace operator of `a(r) cos (m θ + k z)` is
`(a'' + a' / r - m² a / r²) cos (m θ + k z)`. -/
lemma perpLaplacian (h : IsHelicalFunctionOn S f m k a) (hS : IsOpen S)
    (hS0 : S ⊆ Set.Ioi 0) (hf : ∀ R ∈ S, ∀ φ Z, ContDiffAt ℝ 2 f (cylindricalPoint R φ Z))
    (ha : ∀ r ∈ S, HasDerivAt a (a' r) r) (ha' : ∀ r ∈ S, HasDerivAt a' (a'' r) r) :
    IsHelicalFunctionOn S (Plasma.perpLaplacian f) m k
      (fun r => a'' r + a' r / r - m ^ 2 * a r / r ^ 2) := by
  intro R φ Z hR
  have h1 : HasDerivAt (fun φ => -(m * a R * sin (m * φ + k * Z)))
      (-(m * a R * (cos (m * φ + k * Z) * m))) φ :=
    (((((hasDerivAt_id' φ).const_mul m).add_const (k * Z)).sin.const_mul (m * a R)).fun_neg
      ).congr_deriv (by ring)
  have hR0 : R ≠ 0 := (hS0 hR).ne'
  rw [perpLaplacian_cylindrical (hf R hR φ Z) hR0
    ((hS.eventually_mem hR).mono fun r hr => (h.hasDerivAt hS hr (ha r hr) φ Z).1)
    (.of_forall fun φ => (h.hasDerivAt hS hR (ha R hR) φ Z).2.1) ((ha' R hR).mul_const _) h1]
  field_simp
  ring

end IsHelicalFunctionOn

/-!

## C. The outer equation

-/

/-- The force `B₀ ∂_z Δ⊥ψ - [ψ, Δ⊥ψ]` in the equation for the vorticity of reduced
magnetohydrodynamics, up to the factor `-1 / μ₀`. -/
noncomputable def staticVorticityForce (B₀ : ℝ) (ψ : Space → ℝ) (x : Space) : ℝ :=
  B₀ * ∂[2] (perpLaplacian ψ) x - poissonBracket ψ (perpLaplacian ψ) x

/-- A partial derivative of `f + ε g`. -/
private lemma deriv_add_smul {f g : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (ε : ℝ) (i : Fin 3) :
    ∂[i] (fun x => f x + ε * g x) x = ∂[i] f x + ε * ∂[i] g x := by
  simp only [Space.deriv_eq]
  rw [(hf.hasFDerivAt.fun_add (hg.hasFDerivAt.const_mul ε)).fderiv]
  simp

/-- The partial derivatives of functions that are equal near a point. -/
private lemma deriv_congr_nhds {f g : Space → ℝ} {x : Space} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    ∂[i] f x = ∂[i] g x := by
  rw [Space.deriv_eq, Space.deriv_eq, h.fderiv_eq]

/-- The perpendicular Laplace operator of a function with three derivatives is differentiable. -/
private lemma differentiableAt_perpLaplacian {f : Space → ℝ} {x : Space}
    (hf : ContDiffAt ℝ 3 f x) : DifferentiableAt ℝ (perpLaplacian f) x := by
  have h1 (i : Fin 3) : ContDiffAt ℝ 1 (∂[i] (∂[i] f)) x :=
    contDiffAt_space_deriv (n := 1) (contDiffAt_space_deriv (n := 2) hf i) i
  exact ((h1 0).add (h1 1)).differentiableAt one_ne_zero

/-- The perpendicular Laplace operator of `f + ε g`. -/
private lemma perpLaplacian_add_smul {f g : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ 3 f x)
    (hg : ContDiffAt ℝ 3 g x) (ε : ℝ) :
    perpLaplacian (fun x => f x + ε * g x) x = perpLaplacian f x + ε * perpLaplacian g x := by
  have e (i : Fin 3) : ∂[i] (∂[i] (fun x => f x + ε * g x)) x =
      ∂[i] (∂[i] f) x + ε * ∂[i] (∂[i] g) x := by
    have h : ∂[i] (fun x => f x + ε * g x) =ᶠ[𝓝 x] fun x => ∂[i] f x + ε * ∂[i] g x :=
      ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun y hy =>
        deriv_add_smul (hy.1.differentiableAt (by simp)) (hy.2.differentiableAt (by simp)) ε i
    rw [deriv_congr_nhds h, deriv_add_smul
      ((contDiffAt_space_deriv (n := 2) hf i).differentiableAt (by simp))
      ((contDiffAt_space_deriv (n := 2) hg i).differentiableAt (by simp))]
  have e0 := e 0
  have e1 := e 1
  unfold perpLaplacian
  linear_combination e0 + e1

/-- The derivative of the force with respect to the amplitude of a perturbation. -/
private lemma hasDerivAt_force {B₀ : ℝ} {f g : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ 3 f x)
    (hg : ContDiffAt ℝ 3 g x) :
    HasDerivAt (fun ε => staticVorticityForce B₀ (fun x => f x + ε * g x) x)
      (B₀ * ∂[2] (perpLaplacian g) x - poissonBracket f (perpLaplacian g) x -
        poissonBracket g (perpLaplacian f) x) 0 := by
  have f1 := hf.differentiableAt (by simp)
  have g1 := hg.differentiableAt (by simp)
  have hL (ε : ℝ) (i : Fin 3) : ∂[i] (perpLaplacian (fun x => f x + ε * g x)) x =
      ∂[i] (perpLaplacian f) x + ε * ∂[i] (perpLaplacian g) x := by
    rw [← deriv_add_smul (differentiableAt_perpLaplacian hf) (differentiableAt_perpLaplacian hg)]
    exact deriv_congr_nhds (((hf.eventually (by simp)).and (hg.eventually (by simp))).mono
      fun y hy => perpLaplacian_add_smul hy.1 hy.2 ε) i
  have hpoly : (fun ε => staticVorticityForce B₀ (fun x => f x + ε * g x) x) = fun ε =>
      (staticVorticityForce B₀ f x + ε * (B₀ * ∂[2] (perpLaplacian g) x -
        poissonBracket f (perpLaplacian g) x - poissonBracket g (perpLaplacian f) x)) +
          ε ^ 2 * (-poissonBracket g (perpLaplacian g) x) := by
    funext ε
    simp only [staticVorticityForce, poissonBracket, hL, deriv_add_smul f1 g1]
    ring
  rw [hpoly]
  refine ((((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
  simp

variable {S : Set ℝ} {Ψ₀ Ψ₁ : Space → ℝ} {m k B₀ : ℝ} {ψ₀ ψ₀' ψ₀'' ψ₀''' ψ₁ ψ₁' ψ₁'' ψ₁''' : ℝ → ℝ}

/-- The force of first order in the amplitude of a perturbation `ψ₁(r) cos (m θ + k z)` of the flux
function `ψ₀(r)` is
`-sin (m θ + k z) (F (ψ₁'' + ψ₁' / r - m² ψ₁ / r²) + (m / r) (ψ₀'' + ψ₀' / r)' ψ₁)` with
`F = k B₀ - m ψ₀' / r`. -/
lemma hasDerivAt_staticVorticityForce (hS : IsOpen S)
    (hS0 : S ⊆ Set.Ioi 0) (h₀ : IsHelicalFunctionOn S Ψ₀ 0 0 ψ₀)
    (h₁ : IsHelicalFunctionOn S Ψ₁ m k ψ₁)
    (hΨ₀ : ∀ R ∈ S, ∀ φ Z, ContDiffAt ℝ 3 Ψ₀ (cylindricalPoint R φ Z))
    (hΨ₁ : ∀ R ∈ S, ∀ φ Z, ContDiffAt ℝ 3 Ψ₁ (cylindricalPoint R φ Z))
    (f₁ : ∀ r ∈ S, HasDerivAt ψ₀ (ψ₀' r) r) (f₂ : ∀ r ∈ S, HasDerivAt ψ₀' (ψ₀'' r) r)
    (f₃ : ∀ r ∈ S, HasDerivAt ψ₀'' (ψ₀''' r) r)
    (g₁ : ∀ r ∈ S, HasDerivAt ψ₁ (ψ₁' r) r) (g₂ : ∀ r ∈ S, HasDerivAt ψ₁' (ψ₁'' r) r)
    (g₃ : ∀ r ∈ S, HasDerivAt ψ₁'' (ψ₁''' r) r) (hR : R ∈ S) (φ Z : ℝ) :
    HasDerivAt (fun ε => staticVorticityForce B₀ (fun x => Ψ₀ x + ε * Ψ₁ x)
        (cylindricalPoint R φ Z))
      (-(sin (m * φ + k * Z) * ((k * B₀ - m * ψ₀' R / R) *
          (ψ₁'' R + ψ₁' R / R - m ^ 2 * ψ₁ R / R ^ 2) +
        m / R * (ψ₀''' R + ψ₀'' R / R - ψ₀' R / R ^ 2) * ψ₁ R))) 0 := by
  have hR' : R ≠ 0 := (hS0 hR).ne'
  have d₀ := (hΨ₀ R hR φ Z).differentiableAt (by simp)
  have d₁ := (hΨ₁ R hR φ Z).differentiableAt (by simp)
  have D₀ := differentiableAt_perpLaplacian (hΨ₀ R hR φ Z)
  have D₁ := differentiableAt_perpLaplacian (hΨ₁ R hR φ Z)
  have L₀ := h₀.perpLaplacian hS hS0 (fun R hR φ Z => (hΨ₀ R hR φ Z).of_le (by norm_num)) f₁ f₂
  have L₁ := h₁.perpLaplacian hS hS0 (fun R hR φ Z => (hΨ₁ R hR φ Z).of_le (by norm_num)) g₁ g₂
  have hLd {a a' a'' a''' : ℝ → ℝ} (m : ℝ) (e₁ : ∀ r ∈ S, HasDerivAt a (a' r) r)
      (e₂ : ∀ r ∈ S, HasDerivAt a' (a'' r) r) (e₃ : ∀ r ∈ S, HasDerivAt a'' (a''' r) r) :
      HasDerivAt (fun r => a'' r + a' r / r - m ^ 2 * a r / r ^ 2)
        (a''' R + (a'' R * R - a' R) / R ^ 2 -
          (m ^ 2 * a' R * R ^ 2 - m ^ 2 * a R * (2 * R)) / (R ^ 2) ^ 2) R := by
    refine (((e₃ R hR).fun_add ((e₂ R hR).fun_div (hasDerivAt_id' R) hR')).fun_sub
      (((e₁ R hR).const_mul (m ^ 2)).fun_div (hasDerivAt_pow 2 R) (pow_ne_zero 2 hR'))
        ).congr_deriv ?_
    push_cast
    ring
  obtain ⟨a1, a2, -⟩ := h₀.hasDerivAt hS hR (f₁ R hR) φ Z
  obtain ⟨b1, b2, -⟩ := h₁.hasDerivAt hS hR (g₁ R hR) φ Z
  obtain ⟨A1, A2, -⟩ := L₀.hasDerivAt hS hR (hLd 0 f₁ f₂ f₃) φ Z
  obtain ⟨C1, C2, C3⟩ := L₁.hasDerivAt hS hR (hLd m g₁ g₂ g₃) φ Z
  refine (hasDerivAt_force (hΨ₀ R hR φ Z) (hΨ₁ R hR φ Z)).congr_deriv ?_
  rw [poissonBracket_cylindrical hR' d₀ D₁ a1 a2 C1 C2,
    poissonBracket_cylindrical hR' d₁ D₀ b1 b2 A1 A2,
    ← C3.unique (hasDerivAt_cylindricalPoint_axial D₁)]
  simp only [zero_mul, add_zero, Real.cos_zero, Real.sin_zero, mul_zero, neg_zero, mul_one]
  field_simp
  ring

/-- The forces of first order in the amplitude balance on the cylinder of the radius `r` if and only
if `ψ₁` satisfies the outer equation there. The functions are smooth on an open set `S` of radii
that contains `r`. This set need not contain the radius of the resonant surface. -/
lemma cylindricalOuterEquation_iff (hmk : m ≠ 0 ∨ k ≠ 0) (hS : IsOpen S)
    (hS0 : S ⊆ Set.Ioi 0) (h₀ : IsHelicalFunctionOn S Ψ₀ 0 0 ψ₀)
    (h₁ : IsHelicalFunctionOn S Ψ₁ m k ψ₁)
    (hΨ₀ : ∀ R ∈ S, ∀ φ Z, ContDiffAt ℝ 3 Ψ₀ (cylindricalPoint R φ Z))
    (hΨ₁ : ∀ R ∈ S, ∀ φ Z, ContDiffAt ℝ 3 Ψ₁ (cylindricalPoint R φ Z))
    (f₁ : ∀ r ∈ S, HasDerivAt ψ₀ (ψ₀' r) r) (f₂ : ∀ r ∈ S, HasDerivAt ψ₀' (ψ₀'' r) r)
    (f₃ : ∀ r ∈ S, HasDerivAt ψ₀'' (ψ₀''' r) r)
    (g₁ : ∀ r ∈ S, HasDerivAt ψ₁ (ψ₁' r) r) (g₂ : ∀ r ∈ S, HasDerivAt ψ₁' (ψ₁'' r) r)
    (g₃ : ∀ r ∈ S, HasDerivAt ψ₁'' (ψ₁''' r) r) (hR : R ∈ S) :
    (∀ φ Z, HasDerivAt (fun ε => staticVorticityForce B₀ (fun x => Ψ₀ x + ε * Ψ₁ x)
        (cylindricalPoint R φ Z)) 0 0) ↔
      (k * B₀ - m * ψ₀' R / R) * (ψ₁'' R + ψ₁' R / R - m ^ 2 * ψ₁ R / R ^ 2) +
        m / R * (ψ₀''' R + ψ₀'' R / R - ψ₀' R / R ^ 2) * ψ₁ R = 0 := by
  have key := hasDerivAt_staticVorticityForce (B₀ := B₀) hS hS0 h₀ h₁ hΨ₀ hΨ₁ f₁ f₂ f₃
    g₁ g₂ g₃ hR
  constructor
  · intro h
    obtain ⟨φ, Z, hs⟩ : ∃ φ Z, sin (m * φ + k * Z) = 1 := by
      rcases hmk with hm | hk
      · refine ⟨Real.pi / 2 / m, 0, ?_⟩
        rw [mul_zero, add_zero, mul_div_cancel₀ _ hm, Real.sin_pi_div_two]
      · refine ⟨0, Real.pi / 2 / k, ?_⟩
        rw [mul_zero, zero_add, mul_div_cancel₀ _ hk, Real.sin_pi_div_two]
    have h2 := (key φ Z).unique (h φ Z)
    rw [hs, one_mul, neg_eq_zero] at h2
    exact h2
  · intro h φ Z
    refine (key φ Z).congr_deriv ?_
    rw [h, mul_zero, neg_zero]

/-- Away from the resonant surface the outer equation determines the second derivative of the flux
function in terms of the gradient `j'` of the current density `j = -(ψ₀'' + ψ₀' / r) / μ₀` and of
the wave number `F` along the magnetic field. -/
lemma cylindricalOuterEquation_iff_current {𝓕 : FreeSpace} {r F j' W y y' y'' : ℝ} (hr : r ≠ 0)
    (hF : F ≠ 0) (hj : j' = -(W / 𝓕.μ₀)) :
    F * (y'' + y' / r - m ^ 2 * y / r ^ 2) + m / r * W * y = 0 ↔
      y'' + y' / r - m ^ 2 * y / r ^ 2 = m * 𝓕.μ₀ * j' / (r * F) * y := by
  have hμ := 𝓕.μ₀_ne_zero
  rw [hj, ← sub_eq_zero (a := y'' + y' / r - m ^ 2 * y / r ^ 2)]
  have h : F * (y'' + y' / r - m ^ 2 * y / r ^ 2) + m / r * W * y =
      F * (y'' + y' / r - m ^ 2 * y / r ^ 2 - m * 𝓕.μ₀ * -(W / 𝓕.μ₀) / (r * F) * y) := by
    field_simp
    ring
  rw [h, mul_eq_zero, or_iff_right hF]

end Plasma
