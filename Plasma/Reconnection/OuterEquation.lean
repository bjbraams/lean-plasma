/-
Copyright (c) 2026 Bastiaan Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
module

public import Plasma.Equilibrium.HarrisSheet
public import Plasma.Magnetohydrodynamics.Reduced
public import Plasma.Reconnection.HarrisTearing
/-!

# The outer equation of the tearing mode

## i. Overview

A plane current sheet has the flux function `ψ₀(x)`. The component of the magnetic field along `y`
is `-ψ₀'`. A tearing mode changes the flux function by `ψ₁(x) cos (k y)` and grows slowly in
comparison with the time of Alfvén waves. Outside a thin layer inertia and resistivity are then
negligible, and the equation of motion of reduced magnetohydrodynamics is the balance of forces
`[ψ, ∇_⊥² ψ] = 0`. All quantities are independent of `z`. The terms of first order in the amplitude
of the mode give the outer equation

`ψ₀' (ψ₁'' - k² ψ₁) = ψ₀''' ψ₁`.

It is singular at the surface `ψ₀' = 0`, where the wave vector is perpendicular to the field. For a
Harris sheet of half-width `a` it is `ψ₁'' = (k² - 2 / (a² cosh² (x / a))) ψ₁`, which has the
explicit solution of the module on the Harris tearing mode.

The geometry is a plane sheet. The same linearization in a cylinder has further terms.

## ii. Key results

- `Plasma.hasDerivAt_poissonBracket_sheet` : The force of first order in the amplitude.
- `Plasma.outerEquation_iff` : The balance of forces of first order is the outer equation.
- `Plasma.HarrisSheet.outerEquation_iff` : The outer equation of a Harris sheet.

## iii. Table of contents

- A. Flux functions of a sheet
- B. The outer equation
- C. The Harris sheet

## iv. References

* H. P. Furth, J. Killeen and M. N. Rosenbluth, Finite-resistivity instabilities of a sheet pinch.
  [ref: furth_killeen_rosenbluth_1963]
* R. Fitzpatrick, Plasma Physics: An Introduction. [ref: fitzpatrick_2022]
-/

@[expose] public section

namespace Plasma

open Space Real

/-!

## A. Flux functions of a sheet

-/

/-- The flux function `ψ₀(x) + ε ψ₁(x) cos (k y)` of a sheet with a perturbation of the amplitude
`ε`. -/
noncomputable def perturbedSheetFlux (ψ₀ ψ₁ : ℝ → ℝ) (k ε : ℝ) (x : Space) : ℝ :=
  ψ₀ (x 0) + ε * (ψ₁ (x 0) * cos (k * x 1))

/-- The derivatives of a function `g(x) + a h(x) c(y)`. -/
private lemma deriv_sheet {g h c : ℝ → ℝ} {g' h' c' : ℝ} {x : Space} (a : ℝ)
    (hg : HasDerivAt g g' (x 0)) (hh : HasDerivAt h h' (x 0)) (hc : HasDerivAt c c' (x 1)) :
    ∂[0] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) x = g' + a * (h' * c (x 1)) ∧
      ∂[1] (fun x : Space => g (x 0) + a * (h (x 0) * c (x 1))) x = a * (h (x 0) * c') := by
  have hx (j : Fin 3) : HasFDerivAt (fun x : Space => x j) (fderiv ℝ (fun x : Space => x j) x) x :=
    (by fun_prop : DifferentiableAt ℝ (fun x : Space => x j) x).hasFDerivAt
  have hd (i j : Fin 3) : fderiv ℝ (fun x : Space => x j) x (basis i) = if i = j then 1 else 0 := by
    rw [← Space.deriv_eq, Space.deriv_component]
  have e1 : HasFDerivAt (fun x : Space => g (x 0)) _ x :=
    hg.comp_hasFDerivAt (f := fun x : Space => x 0) x (hx 0)
  have e2 : HasFDerivAt (fun x : Space => h (x 0)) _ x :=
    hh.comp_hasFDerivAt (f := fun x : Space => x 0) x (hx 0)
  have e3 : HasFDerivAt (fun x : Space => c (x 1)) _ x :=
    hc.comp_hasFDerivAt (f := fun x : Space => x 1) x (hx 1)
  have e := e1.fun_add ((e2.fun_mul e3).const_mul a)
  constructor <;>
  · rw [Space.deriv_eq, e.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hd]
    simp [mul_comm]

variable {ψ₀ ψ₀' ψ₀'' ψ₀''' ψ₁ ψ₁' ψ₁'' ψ₁''' : ℝ → ℝ} {k : ℝ}

/-- The derivative of `cos (k y)`. -/
private lemma hasDerivAt_cos_mul (k y : ℝ) :
    HasDerivAt (fun y => cos (k * y)) (-(k * sin (k * y))) y := by
  refine ((hasDerivAt_id' y).const_mul k).cos.congr_deriv ?_
  ring

/-- The derivative of `-k sin (k y)`. -/
private lemma hasDerivAt_sin_mul (k y : ℝ) :
    HasDerivAt (fun y => -(k * sin (k * y))) (-(k ^ 2 * cos (k * y))) y := by
  refine (((hasDerivAt_id' y).const_mul k).sin.const_mul k).fun_neg.congr_deriv ?_
  ring

/-- The perpendicular Laplace operator of the perturbed flux function is
`ψ₀'' + ε (ψ₁'' - k² ψ₁) cos (k y)`. -/
lemma perpLaplacian_perturbedSheetFlux (h₁ : ∀ x, HasDerivAt ψ₀ (ψ₀' x) x)
    (h₂ : ∀ x, HasDerivAt ψ₀' (ψ₀'' x) x) (g₁ : ∀ x, HasDerivAt ψ₁ (ψ₁' x) x)
    (g₂ : ∀ x, HasDerivAt ψ₁' (ψ₁'' x) x) (ε : ℝ) :
    perpLaplacian (perturbedSheetFlux ψ₀ ψ₁ k ε) =
      perturbedSheetFlux ψ₀'' (fun x => ψ₁'' x - k ^ 2 * ψ₁ x) k ε := by
  funext x
  have e0 : ∂[0] (perturbedSheetFlux ψ₀ ψ₁ k ε) =
      fun x => ψ₀' (x 0) + ε * (ψ₁' (x 0) * cos (k * x 1)) :=
    funext fun x => (deriv_sheet ε (h₁ _) (g₁ _) (hasDerivAt_cos_mul k _)).1
  have e1 : ∂[1] (perturbedSheetFlux ψ₀ ψ₁ k ε) =
      fun x => 0 + ε * (ψ₁ (x 0) * -(k * sin (k * x 1))) := by
    funext x
    rw [zero_add]
    exact (deriv_sheet ε (h₁ _) (g₁ _) (hasDerivAt_cos_mul k _)).2
  have e2 := (deriv_sheet (x := x) ε (h₂ _) (g₂ _) (hasDerivAt_cos_mul k _)).1
  have e3 := (deriv_sheet (x := x) (g := fun _ => 0) ε (hasDerivAt_const _ 0) (g₁ _)
    (hasDerivAt_sin_mul k _)).2
  rw [perpLaplacian, e0, e1, e2, e3, perturbedSheetFlux]
  ring

/-!

## B. The outer equation

-/

/-- The bracket `[ψ, ∇_⊥² ψ]` of the perturbed flux function is, to first order in the amplitude,
`k sin (k y) (ψ₀''' ψ₁ - ψ₀' (ψ₁'' - k² ψ₁))`. -/
theorem hasDerivAt_poissonBracket_sheet (h₁ : ∀ x, HasDerivAt ψ₀ (ψ₀' x) x)
    (h₂ : ∀ x, HasDerivAt ψ₀' (ψ₀'' x) x) (h₃ : ∀ x, HasDerivAt ψ₀'' (ψ₀''' x) x)
    (g₁ : ∀ x, HasDerivAt ψ₁ (ψ₁' x) x) (g₂ : ∀ x, HasDerivAt ψ₁' (ψ₁'' x) x)
    (g₃ : ∀ x, HasDerivAt ψ₁'' (ψ₁''' x) x) (x : Space) :
    HasDerivAt (fun ε => poissonBracket (perturbedSheetFlux ψ₀ ψ₁ k ε)
        (perpLaplacian (perturbedSheetFlux ψ₀ ψ₁ k ε)) x)
      (k * sin (k * x 1) * (ψ₀''' (x 0) * ψ₁ (x 0) -
        ψ₀' (x 0) * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)))) 0 := by
  have hj (y : ℝ) : HasDerivAt (fun x => ψ₁'' x - k ^ 2 * ψ₁ x) (ψ₁''' y - k ^ 2 * ψ₁' y) y :=
    (g₃ y).fun_sub ((g₁ y).const_mul (k ^ 2))
  have hpoly : (fun ε => poissonBracket (perturbedSheetFlux ψ₀ ψ₁ k ε)
      (perpLaplacian (perturbedSheetFlux ψ₀ ψ₁ k ε)) x) = fun ε =>
      ε * (k * sin (k * x 1) * (ψ₀''' (x 0) * ψ₁ (x 0) -
        ψ₀' (x 0) * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)))) +
      ε ^ 2 * (k * sin (k * x 1) * cos (k * x 1) * (ψ₁ (x 0) * (ψ₁''' (x 0) - k ^ 2 * ψ₁' (x 0)) -
        ψ₁' (x 0) * (ψ₁'' (x 0) - k ^ 2 * ψ₁ (x 0)))) := by
    funext ε
    rw [perpLaplacian_perturbedSheetFlux h₁ h₂ g₁ g₂]
    have a := deriv_sheet (x := x) ε (h₁ _) (g₁ _) (hasDerivAt_cos_mul k _)
    have b := deriv_sheet (x := x) ε (h₃ _) (hj _) (hasDerivAt_cos_mul k _)
    unfold poissonBracket perturbedSheetFlux
    rw [a.1, a.2, b.1, b.2]
    ring
  rw [hpoly]
  refine (((hasDerivAt_id' (0 : ℝ)).mul_const _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
  simp

/-- The forces of first order in the amplitude balance everywhere if and only if `ψ₁` satisfies the
outer equation. -/
theorem outerEquation_iff (hk : k ≠ 0) (h₁ : ∀ x, HasDerivAt ψ₀ (ψ₀' x) x)
    (h₂ : ∀ x, HasDerivAt ψ₀' (ψ₀'' x) x) (h₃ : ∀ x, HasDerivAt ψ₀'' (ψ₀''' x) x)
    (g₁ : ∀ x, HasDerivAt ψ₁ (ψ₁' x) x) (g₂ : ∀ x, HasDerivAt ψ₁' (ψ₁'' x) x)
    (g₃ : ∀ x, HasDerivAt ψ₁'' (ψ₁''' x) x) :
    (∀ x : Space, HasDerivAt (fun ε => poissonBracket (perturbedSheetFlux ψ₀ ψ₁ k ε)
        (perpLaplacian (perturbedSheetFlux ψ₀ ψ₁ k ε)) x) 0 0) ↔
      ∀ x, ψ₀' x * (ψ₁'' x - k ^ 2 * ψ₁ x) = ψ₀''' x * ψ₁ x := by
  have key (x : Space) := hasDerivAt_poissonBracket_sheet (k := k) h₁ h₂ h₃ g₁ g₂ g₃ x
  constructor
  · intro h r
    set x : Space := r • basis 0 + (π / (2 * k)) • basis 1
    have hx0 : x 0 = r := by simp [x, Space.basis_apply]
    have hx1 : k * x 1 = π / 2 := by
      simp [x, Space.basis_apply]
      field_simp
    have h4 := (key x).unique (h x)
    rw [hx0, hx1, sin_pi_div_two, mul_one, mul_eq_zero, or_iff_right hk] at h4
    linarith
  · intro h x
    refine (key x).congr_deriv ?_
    rw [h]
    ring

/-!

## C. The Harris sheet

-/

/-- For a Harris sheet the outer equation away from the plane of reversal is
`ψ₁'' = (k² - 2 / (a² cosh² (x / a))) ψ₁`. The derivative of the flux function is `-B`, and its
third derivative is the second derivative of `-B`. -/
theorem HarrisSheet.outerEquation_iff (H : HarrisSheet) (hB : H.B₀ ≠ 0) {B' B'' : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt H.magneticField (B' x) x) (h₂ : ∀ x, HasDerivAt B' (B'' x) x) {x : ℝ}
    (hx : x ≠ 0) (y y'' : ℝ) :
    -H.magneticField x * (y'' - k ^ 2 * y) = -B'' x * y ↔
      y'' = (k ^ 2 - 2 / (H.a ^ 2 * cosh (x / H.a) ^ 2)) * y := by
  have ha := H.a_pos.ne'
  have hc (x : ℝ) : cosh (x / H.a) ≠ 0 := (cosh_pos _).ne'
  have hs : sinh (x / H.a) ≠ 0 := by
    rw [Ne, sinh_eq_zero, div_eq_zero_iff, not_or]
    exact ⟨hx, ha⟩
  have hdiv (x : ℝ) : HasDerivAt (fun x => x / H.a) (1 / H.a) x := (hasDerivAt_id' x).div_const H.a
  have e1 (x : ℝ) : B' x = H.B₀ / H.a / cosh (x / H.a) ^ 2 := by
    have h0 := HarrisSheet.hasDerivAt_tanh (x / H.a)
    have h3 := (h0.comp x (hdiv x)).const_mul H.B₀
    have h : HasDerivAt H.magneticField (H.B₀ * (1 / cosh (x / H.a) ^ 2 * (1 / H.a))) x := h3
    rw [(h₁ x).unique h]
    ring
  have e2 : B'' x = -(2 / (H.a ^ 2 * cosh (x / H.a) ^ 2)) * H.magneticField x := by
    have h3 := h₂ x
    rw [funext e1] at h3
    have h4 := ((((hdiv x).cosh.fun_pow 2).fun_inv (pow_ne_zero 2 (hc x))).const_mul
      (H.B₀ / H.a))
    simp only [← div_eq_mul_inv] at h4
    refine (h3.unique h4).trans ?_
    have hcx := hc x
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [magneticField, tanh_eq_sinh_div_cosh]
    field_simp
  have hB0 : H.magneticField x ≠ 0 := by
    rw [magneticField, tanh_eq_sinh_div_cosh]
    exact mul_ne_zero hB (div_ne_zero hs (hc x))
  rw [e2]
  constructor
  · intro h
    have h5 : H.magneticField x *
        (y'' - (k ^ 2 - 2 / (H.a ^ 2 * cosh (x / H.a) ^ 2)) * y) = 0 := by
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hB0)
  · rintro rfl
    ring

end Plasma
