/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.Magnetohydrodynamics.Reduced
public import Plasma.VectorCalculus.BoxEvolution
import Plasma.VectorCalculus.TimeDerivative
import Plasma.VectorCalculus.FixedTime
/-!

# The energy of reduced magnetohydrodynamics

The energy balance of the equations for a strong axial field.

## i. Overview

Reduced magnetohydrodynamics describes a plasma in a strong axial field by the stream function `χ`
of the velocity and the flux function `ψ` of the perpendicular magnetic field. The energy density is

`w = ρ |∇⊥χ|² / 2 + |∇⊥ψ|² / (2 μ₀)`.

It satisfies the balance `∂w/∂t = ∇ ⬝ V - η Jz²` with the axial current density `Jz = -∇⊥²ψ / μ₀`
and a vector field `V` that is given explicitly. In a periodic box the integral of the divergence
vanishes. The energy is then constant without resistivity, and otherwise it decreases at the rate
`∫ η Jz²`.

The stream function and the flux function are periodic here, with the periods given by the sides of
the box.

## ii. Key results

- `Plasma.reducedEnergyDensity` : The energy density.
- `Plasma.IsReducedMHD.deriv_reducedEnergyDensity` : The local balance.
- `Plasma.IsReducedMHD.deriv_reducedEnergy` : The rate of change of the energy in a periodic box.
- `Plasma.IsReducedMHD.reducedEnergy_eq` : The energy is constant without resistivity.
- `Plasma.IsReducedMHD.reducedEnergy_le` : The energy does not increase.

## iii. Table of contents

- A. Derivatives of products and sums
- B. The local balance
- C. The energy in a periodic box

## iv. References

* H. R. Strauss, Nonlinear, three-dimensional magnetohydrodynamics of noncircular tokamaks.
  [ref: strauss_1976]
-/

@[expose] public section

namespace Plasma

open Time Space Electromagnetism MeasureTheory

/-!

## A. Derivatives of products and sums

-/

/-- The product rule for the partial derivatives of two functions of position. -/
private lemma space_deriv_mul {f g : Space → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin 3) (x : Space) :
    ∂[i] (fun x => f x * g x) x = f x * ∂[i] g x + g x * ∂[i] f x := by
  simp only [Space.deriv_eq]
  rw [fderiv_fun_mul (hf x) (hg x)]
  rfl

/-- The partial derivative of a linear combination of four functions is the linear combination of
the partial derivatives. -/
private lemma space_deriv_linear {f₁ f₂ f₃ f₄ : Space → ℝ} (h₁ : Differentiable ℝ f₁)
    (h₂ : Differentiable ℝ f₂) (h₃ : Differentiable ℝ f₃) (h₄ : Differentiable ℝ f₄)
    (c₁ c₂ c₃ c₄ : ℝ) (i : Fin 3) (x : Space) :
    ∂[i] (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) x =
      c₁ * ∂[i] f₁ x + c₂ * ∂[i] f₂ x + c₃ * ∂[i] f₃ x + c₄ * ∂[i] f₄ x := by
  have h := ((((h₁ x).hasFDerivAt.const_mul c₁).fun_add ((h₂ x).hasFDerivAt.const_mul c₂)).fun_add
    ((h₃ x).hasFDerivAt.const_mul c₃)).fun_add ((h₄ x).hasFDerivAt.const_mul c₄)
  simp only [Space.deriv_eq, h.fderiv]
  rfl

/-- The partial derivatives of a twice continuously differentiable function are differentiable. -/
private lemma differentiable_space_deriv {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (∂[i] f) := by
  have h1 : ContDiff ℝ 1 fun x => fderiv ℝ f x (basis i) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact h1.differentiable one_ne_zero

/-- The divergence of a vector field of the form of the energy flux of reduced magnetohydrodynamics,
for arbitrary functions in the place of the stream function, the flux function, their time
derivatives, the vorticity and the current. -/
private lemma div_energyFlux {χ Φ ψ Ψ w J : Space → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hΦ : ContDiff ℝ 2 Φ) (hψ : ContDiff ℝ 2 ψ) (hΨ : ContDiff ℝ 2 Ψ) (hw : ContDiff ℝ 2 w)
    (hJ : ContDiff ℝ 2 J) (ρ c B₀ : ℝ) (x : Space) :
    (∇ ⬝ fun x => (!₂[ρ * (χ x * ∂[0] Φ x) + c * (Ψ x * ∂[0] ψ x) +
          ρ / 2 * (χ x * χ x * ∂[1] w x) + 1 * (ψ x * ∂[1] (fun x => χ x * J x) x),
        ρ * (χ x * ∂[1] Φ x) + c * (Ψ x * ∂[1] ψ x) +
          -(ρ / 2) * (χ x * χ x * ∂[0] w x) + -1 * (ψ x * ∂[0] (fun x => χ x * J x) x),
        -B₀ * (χ x * J x)] : EuclideanSpace ℝ (Fin 3))) x =
      ρ * (∂[0] χ x * ∂[0] Φ x + ∂[1] χ x * ∂[1] Φ x + χ x * perpLaplacian Φ x) +
        c * (∂[0] ψ x * ∂[0] Ψ x + ∂[1] ψ x * ∂[1] Ψ x + Ψ x * perpLaplacian ψ x) +
        ρ * χ x * poissonBracket χ w x + χ x * poissonBracket ψ J x - J x * poissonBracket χ ψ x -
        B₀ * (χ x * ∂[2] J x + J x * ∂[2] χ x) := by
  have hχJ : ContDiff ℝ 2 fun x => χ x * J x := hχ.mul hJ
  have dχ : Differentiable ℝ χ := hχ.differentiable two_ne_zero
  have dψ : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have dΨ : Differentiable ℝ Ψ := hΨ.differentiable two_ne_zero
  have dJ : Differentiable ℝ J := hJ.differentiable two_ne_zero
  have ddΦ := differentiable_space_deriv hΦ
  have ddψ := differentiable_space_deriv hψ
  have ddw := differentiable_space_deriv hw
  have ddχJ := differentiable_space_deriv hχJ
  have h0 := space_deriv_linear (dχ.fun_mul (ddΦ 0)) (dΨ.fun_mul (ddψ 0))
    ((dχ.fun_mul dχ).fun_mul (ddw 1)) (dψ.fun_mul (ddχJ 1)) ρ c (ρ / 2) 1 0 x
  have h1 := space_deriv_linear (dχ.fun_mul (ddΦ 1)) (dΨ.fun_mul (ddψ 1))
    ((dχ.fun_mul dχ).fun_mul (ddw 0)) (dψ.fun_mul (ddχJ 0)) ρ c (-(ρ / 2)) (-1) 1 x
  have h2 : ∂[2] (fun x => -B₀ * (χ x * J x)) x = -B₀ * ∂[2] (fun x => χ x * J x) x :=
    congrArg (fun L => L (basis 2)) ((dχ.fun_mul dJ x).hasFDerivAt.const_mul (-B₀)).fderiv
  have hcw : ∂[1] (∂[0] w) x = ∂[0] (∂[1] w) x := congrFun (Space.deriv_commute w hw) x
  have hcJ : ∂[1] (∂[0] fun x => χ x * J x) x = ∂[0] (∂[1] fun x => χ x * J x) x :=
    congrFun (Space.deriv_commute _ hχJ) x
  rw [Space.div, Fin.sum_univ_three]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2).trans ?_
  simp only [space_deriv_mul dχ (ddΦ _), space_deriv_mul dΨ (ddψ _),
    space_deriv_mul (dχ.fun_mul dχ) (ddw _), space_deriv_mul dψ (ddχJ _), hcw, hcJ]
  simp only [space_deriv_mul dχ dχ, space_deriv_mul dχ dJ, perpLaplacian, poissonBracket]
  ring

/-!

## B. The local balance

-/

variable (𝓕 : FreeSpace) (ρ B₀ : ℝ) (χ ψ : Time → Space → ℝ)

/-- The energy density `ρ |∇⊥χ|² / 2 + |∇⊥ψ|² / (2 μ₀)` of reduced magnetohydrodynamics. -/
noncomputable def reducedEnergyDensity (t : Time) (x : Space) : ℝ :=
  ρ * ((∂[0] (χ t) x) ^ 2 + (∂[1] (χ t) x) ^ 2) / 2 +
    ((∂[0] (ψ t) x) ^ 2 + (∂[1] (ψ t) x) ^ 2) / (2 * 𝓕.μ₀)

/-- The axial current density `-∇⊥²ψ / μ₀`. -/
noncomputable def reducedCurrent (t : Time) (x : Space) : ℝ := -(perpLaplacian (ψ t) x / 𝓕.μ₀)

/-- The vector field whose divergence is the part of the rate of change of the energy density that
is not due to the resistivity. -/
noncomputable def reducedEnergyFlux (t : Time) (x : Space) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * (χ t x * ∂[0] (fun x => ∂ₜ (fun t => χ t x) t) x) +
      𝓕.μ₀⁻¹ * (∂ₜ (fun t => ψ t x) t * ∂[0] (ψ t) x) +
      ρ / 2 * (χ t x * χ t x * ∂[1] (perpLaplacian (χ t)) x) +
      1 * (ψ t x * ∂[1] (fun x => χ t x * reducedCurrent 𝓕 ψ t x) x),
    ρ * (χ t x * ∂[1] (fun x => ∂ₜ (fun t => χ t x) t) x) +
      𝓕.μ₀⁻¹ * (∂ₜ (fun t => ψ t x) t * ∂[1] (ψ t) x) +
      -(ρ / 2) * (χ t x * χ t x * ∂[0] (perpLaplacian (χ t)) x) +
      -1 * (ψ t x * ∂[0] (fun x => χ t x * reducedCurrent 𝓕 ψ t x) x),
    -B₀ * (χ t x * reducedCurrent 𝓕 ψ t x)]

variable {𝓕 ρ B₀ χ ψ} {η : ℝ}

/-- The perpendicular Laplacian is continuously differentiable `n` times if the function is
continuously differentiable `n + 2` times. -/
private lemma contDiff_perpLaplacian {n : ℕ} {f : Time → Space → ℝ}
    (hf : ContDiff ℝ (n + 2 : ℕ) ↿f) : ContDiff ℝ n ↿(fun t x => perpLaplacian (f t) x) :=
  (contDiff_uncurry_space_deriv (contDiff_uncurry_space_deriv hf 0) 0).add
    (contDiff_uncurry_space_deriv (contDiff_uncurry_space_deriv hf 1) 1)

/-- The rate of change of the energy density in terms of the gradients of the stream function, the
flux function and their time derivatives. -/
private lemma deriv_reducedEnergyDensity_eq (hχ2 : ContDiff ℝ 2 ↿χ) (hψ2 : ContDiff ℝ 2 ↿ψ)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => reducedEnergyDensity 𝓕 ρ χ ψ t x) t =
      ρ * (∂[0] (χ t) x * ∂[0] (fun x => ∂ₜ (fun t => χ t x) t) x +
        ∂[1] (χ t) x * ∂[1] (fun x => ∂ₜ (fun t => χ t x) t) x) +
      (∂[0] (ψ t) x * ∂[0] (fun x => ∂ₜ (fun t => ψ t x) t) x +
        ∂[1] (ψ t) x * ∂[1] (fun x => ∂ₜ (fun t => ψ t x) t) x) / 𝓕.μ₀ := by
  have hμ := 𝓕.μ₀_ne_zero
  have hdt {f : Time → Space → ℝ} (hf : ContDiff ℝ 2 ↿f) (i : Fin 3) :
      HasFDerivAt (fun t => ∂[i] (f t) x) (fderiv ℝ (fun t => ∂[i] (f t) x) t) t ∧
        fderiv ℝ (fun t => ∂[i] (f t) x) t 1 = ∂[i] (fun x => ∂ₜ (fun t => f t x) t) x :=
    ⟨(space_deriv_differentiable_time hf x t).hasFDerivAt, by
      rw [← Time.deriv_eq, time_deriv_comm_space_deriv hf]⟩
  have e : (fun t => reducedEnergyDensity 𝓕 ρ χ ψ t x) = fun t =>
      ρ / 2 * ((∂[0] (χ t) x) ^ 2 + (∂[1] (χ t) x) ^ 2) +
        (2 * 𝓕.μ₀)⁻¹ * ((∂[0] (ψ t) x) ^ 2 + (∂[1] (ψ t) x) ^ 2) := by
    funext t
    rw [reducedEnergyDensity]
    ring
  have h1 := ((((hdt hχ2 0).1.pow 2).fun_add ((hdt hχ2 1).1.pow 2)).const_mul (ρ / 2)).fun_add
    ((((hdt hψ2 0).1.pow 2).fun_add ((hdt hψ2 1).1.pow 2)).const_mul (2 * 𝓕.μ₀)⁻¹)
  rw [e, Time.deriv_eq]
  refine (congrArg (fun L => L (1 : Time)) h1.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, (hdt hχ2 0).2, (hdt hχ2 1).2, (hdt hψ2 0).2,
    (hdt hψ2 1).2, smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

/-- The time derivative commutes with the perpendicular Laplace operator. -/
private lemma time_deriv_perpLaplacian (hχ : ContDiff ℝ 3 ↿χ) (t : Time) (x : Space) :
    ∂ₜ (fun t => perpLaplacian (χ t) x) t =
      perpLaplacian (fun x => ∂ₜ (fun t => χ t x) t) x := by
  have hc (i : Fin 3) : ContDiff ℝ 2 ↿(fun t x => ∂[i] (χ t) x) :=
    contDiff_uncurry_space_deriv (n := 2) hχ i
  have hcomm (i : Fin 3) : ∂ₜ (fun t => ∂[i] (fun x => ∂[i] (χ t) x) x) t =
      ∂[i] (∂[i] fun x => ∂ₜ (fun t => χ t x) t) x := by
    rw [time_deriv_comm_space_deriv (hc i)]
    congr 1
    funext y
    exact time_deriv_comm_space_deriv (hχ.of_le (by norm_num)) t y
  have hd (i : Fin 3) := space_deriv_differentiable_time (i := i) (hc i) x t
  refine Eq.trans ?_ (congrArg₂ (· + ·) (hcomm 0) (hcomm 1))
  simp only [Time.deriv_eq]
  exact congrArg (fun L => L (1 : Time)) (fderiv_fun_add (hd 0) (hd 1))

/-- The rate of change of the energy density is a divergence minus the resistive heating. -/
lemma IsReducedMHD.deriv_reducedEnergyDensity (h : IsReducedMHD 𝓕 ρ η B₀ χ ψ)
    (hχ : ContDiff ℝ 4 ↿χ) (hψ : ContDiff ℝ 4 ↿ψ) (t : Time) (x : Space) :
    ∂ₜ (fun t => reducedEnergyDensity 𝓕 ρ χ ψ t x) t =
      (∇ ⬝ reducedEnergyFlux 𝓕 ρ B₀ χ ψ t) x - η * reducedCurrent 𝓕 ψ t x ^ 2 := by
  have hμ := 𝓕.μ₀_ne_zero
  -- The functions that occur in the flux.
  set Φ : Space → ℝ := fun x => ∂ₜ (fun t => χ t x) t with hΦ
  set Ψ : Space → ℝ := fun x => ∂ₜ (fun t => ψ t x) t with hΨ
  set w : Space → ℝ := perpLaplacian (χ t) with hw
  set J : Space → ℝ := reducedCurrent 𝓕 ψ t with hJ
  have hχt : ContDiff ℝ 4 (χ t) := contDiff_fixedTime hχ t
  have hψt : ContDiff ℝ 4 (ψ t) := contDiff_fixedTime hψ t
  have hΦc : ContDiff ℝ 3 Φ := contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 3) hχ) t
  have hΨc : ContDiff ℝ 3 Ψ := contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 3) hψ) t
  have hwc : ContDiff ℝ 2 w := contDiff_fixedTime (contDiff_perpLaplacian (n := 2) hχ) t
  have hJc : ContDiff ℝ 2 J :=
    ((contDiff_fixedTime (contDiff_perpLaplacian (n := 2) hψ) t).div_const _).neg
  have hdiv := div_energyFlux (hχt.of_le (by norm_num)) (hΦc.of_le (by norm_num))
    (hψt.of_le (by norm_num)) (hΨc.of_le (by norm_num)) hwc hJc ρ 𝓕.μ₀⁻¹ B₀ x
  -- The equations of motion.
  have hJx : perpLaplacian (ψ t) x = -(𝓕.μ₀ * J x) := by
    rw [hJ, reducedCurrent]
    field_simp
  have hflux : Ψ x + poissonBracket (χ t) (ψ t) x + B₀ * ∂[2] (χ t) x = -(η * J x) := by
    have h3 : η / 𝓕.μ₀ * -(𝓕.μ₀ * J x) = -(η * J x) := by field_simp
    rw [← h3, ← hJx]
    exact h.flux t x
  have hvort : ρ * (perpLaplacian Φ x + poissonBracket (χ t) w x) =
      B₀ * ∂[2] J x - poissonBracket (ψ t) J x := by
    rw [← time_deriv_perpLaplacian (hχ.of_le (by norm_num))]
    exact h.vorticity t x
  have hJx' : 𝓕.μ₀⁻¹ * perpLaplacian (ψ t) x = -J x := by
    rw [hJx]
    field_simp
  rw [deriv_reducedEnergyDensity_eq (hχ.of_le (by norm_num)) (hψ.of_le (by norm_num))]
  refine Eq.trans ?_ (congrArg (· - η * J x ^ 2) hdiv.symm)
  simp only [div_eq_mul_inv]
  linear_combination J x * hflux - χ t x * hvort - Ψ x * hJx'

/-!

## C. The energy in a periodic box

-/

variable {a b : Fin 3 → ℝ}

/-- The perpendicular Laplacian of a periodic function is periodic. -/
private lemma IsBoxPeriodic.perpLaplacian {f : Space → ℝ} (hf : IsBoxPeriodic a b f) :
    IsBoxPeriodic a b (perpLaplacian f) := fun i x => by
  have h0 := ((hf.space_deriv 0).space_deriv 0) i x
  have h1 := ((hf.space_deriv 1).space_deriv 1) i x
  exact congrArg₂ (· + ·) h0 h1

/-- The energy of the fluid motion and the perpendicular magnetic field in a box. -/
noncomputable def reducedEnergy (𝓕 : FreeSpace) (ρ : ℝ) (χ ψ : Time → Space → ℝ) (a b : Fin 3 → ℝ)
    (t : Time) : ℝ := ∫ y in Set.Icc a b, reducedEnergyDensity 𝓕 ρ χ ψ t (pointOfCoord y)

/-- The energy flux of reduced magnetohydrodynamics is periodic if the stream function and the flux
function are. -/
private lemma isBoxPeriodic_reducedEnergyFlux (hχp : ∀ t, IsBoxPeriodic a b (χ t))
    (hψp : ∀ t, IsBoxPeriodic a b (ψ t)) (t : Time) :
    IsBoxPeriodic a b (reducedEnergyFlux 𝓕 ρ B₀ χ ψ t) := by
  intro i x
  have hJ : IsBoxPeriodic a b (reducedCurrent 𝓕 ψ t) := fun i x => by
    rw [reducedCurrent, reducedCurrent, (hψp t).perpLaplacian i x]
  have hχJ : IsBoxPeriodic a b fun x => χ t x * reducedCurrent 𝓕 ψ t x := fun i x =>
    congrArg₂ (· * ·) (hχp t i x) (hJ i x)
  have hΦ := IsBoxPeriodic.time_deriv hχp t
  have hΨ := IsBoxPeriodic.time_deriv hψp t
  simp only [reducedEnergyFlux, hχp t i x, hψp t i x, hJ i x, hΨ i x, (hΦ.space_deriv _) i x,
    ((hψp t).space_deriv _) i x, ((hχp t).perpLaplacian.space_deriv _) i x,
    (hχJ.space_deriv _) i x]

/-- The energy density of reduced magnetohydrodynamics is continuously differentiable in time and
position. -/
private lemma contDiff_reducedEnergyDensity (hχ : ContDiff ℝ 4 ↿χ) (hψ : ContDiff ℝ 4 ↿ψ) :
    ContDiff ℝ 1 ↿(reducedEnergyDensity 𝓕 ρ χ ψ) := by
  have h1 {f : Time → Space → ℝ} (hf : ContDiff ℝ 4 ↿f) (i : Fin 3) :
      ContDiff ℝ 1 ↿(fun t x => ∂[i] (f t) x) :=
    (contDiff_uncurry_space_deriv (n := 3) hf i).of_le (by norm_num)
  exact ((contDiff_const.mul (((h1 hχ 0).pow 2).add ((h1 hχ 1).pow 2))).div_const 2).add
    ((((h1 hψ 0).pow 2).add ((h1 hψ 1).pow 2)).div_const (2 * 𝓕.μ₀))

/-- The axial current density is twice continuously differentiable in position. -/
private lemma contDiff_reducedCurrent (hψ : ContDiff ℝ 4 ↿ψ) (t : Time) :
    ContDiff ℝ 2 (reducedCurrent 𝓕 ψ t) :=
  ((contDiff_fixedTime (contDiff_perpLaplacian (n := 2) hψ) t).div_const _).neg

/-- The components of the energy flux of reduced magnetohydrodynamics are continuously
differentiable in position. -/
private lemma contDiff_reducedEnergyFlux (hχ : ContDiff ℝ 4 ↿χ) (hψ : ContDiff ℝ 4 ↿ψ)
    (t : Time) (i : Fin 3) : ContDiff ℝ 1 fun x => reducedEnergyFlux 𝓕 ρ B₀ χ ψ t x i := by
  have hd {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) : ContDiff ℝ 1 (∂[i] f) := by
    have h1 : ContDiff ℝ 1 fun x => fderiv ℝ f x (basis i) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact h1
  have hJ := contDiff_reducedCurrent (𝓕 := 𝓕) hψ t
  have hχt := contDiff_fixedTime hχ t
  have hψt := contDiff_fixedTime hψ t
  have hw : ContDiff ℝ 2 (perpLaplacian (χ t)) :=
    contDiff_fixedTime (contDiff_perpLaplacian (n := 2) hχ) t
  have hΦ : ContDiff ℝ 3 fun x => ∂ₜ (fun t => χ t x) t :=
    contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 3) hχ) t
  have hΨ : ContDiff ℝ 3 fun x => ∂ₜ (fun t => ψ t x) t :=
    contDiff_fixedTime (contDiff_uncurry_time_deriv (n := 3) hψ) t
  have hχJ : ContDiff ℝ 2 fun x => χ t x * reducedCurrent 𝓕 ψ t x :=
    (hχt.of_le (by norm_num)).mul hJ
  have kχ : ContDiff ℝ 1 (χ t) := hχt.of_le (by norm_num)
  have kψ : ContDiff ℝ 1 (ψ t) := hψt.of_le (by norm_num)
  have kΨ := hΨ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have dΦ := hd (hΦ.of_le (by norm_num))
  have dψ := hd (hψt.of_le (by norm_num))
  fin_cases i
  · exact (((contDiff_const.mul (kχ.mul (dΦ 0))).add (contDiff_const.mul (kΨ.mul (dψ 0)))).add
      (contDiff_const.mul ((kχ.mul kχ).mul (hd hw 1)))).add
        (contDiff_const.mul (kψ.mul (hd hχJ 1)))
  · exact (((contDiff_const.mul (kχ.mul (dΦ 1))).add (contDiff_const.mul (kΨ.mul (dψ 1)))).add
      (contDiff_const.mul ((kχ.mul kχ).mul (hd hw 0)))).add
        (contDiff_const.mul (kψ.mul (hd hχJ 0)))
  · exact contDiff_const.mul (hχJ.of_le (by norm_num))

/-- The rate of change of the energy in a periodic box is minus the resistive heating. -/
lemma IsReducedMHD.deriv_reducedEnergy (h : IsReducedMHD 𝓕 ρ η B₀ χ ψ) (hχ : ContDiff ℝ 4 ↿χ)
    (hψ : ContDiff ℝ 4 ↿ψ) (hab : a ≤ b) (hχp : ∀ t, IsBoxPeriodic a b (χ t))
    (hψp : ∀ t, IsBoxPeriodic a b (ψ t)) (t : Time) :
    ∂ₜ (reducedEnergy 𝓕 ρ χ ψ a b) t =
      -∫ y in Set.Icc a b, η * reducedCurrent 𝓕 ψ t (pointOfCoord y) ^ 2 := by
  have hv := contDiff_reducedEnergyFlux (𝓕 := 𝓕) (ρ := ρ) (B₀ := B₀) hχ hψ t
  have h1 := deriv_integral_box_of_balance (w := reducedEnergyDensity 𝓕 ρ χ ψ)
    (contDiff_reducedEnergyDensity hχ hψ) hv (s := fun x => -(η * reducedCurrent 𝓕 ψ t x ^ 2))
    ((continuous_const.mul ((contDiff_reducedCurrent hψ t).continuous.pow 2)).neg)
    (fun x => by rw [h.deriv_reducedEnergyDensity hχ hψ t x, sub_eq_add_neg]) hab
  rw [← integral_box_div_eq_boxFlux hv hab, integral_box_div_eq_zero_of_periodic hv hab
    (isBoxPeriodic_reducedEnergyFlux hχp hψp t), zero_add, integral_neg] at h1
  exact h1

/-- Without resistivity the energy in a periodic box is constant. -/
lemma IsReducedMHD.reducedEnergy_eq (h : IsReducedMHD 𝓕 ρ 0 B₀ χ ψ) (hχ : ContDiff ℝ 4 ↿χ)
    (hψ : ContDiff ℝ 4 ↿ψ) (hab : a ≤ b) (hχp : ∀ t, IsBoxPeriodic a b (χ t))
    (hψp : ∀ t, IsBoxPeriodic a b (ψ t)) (t t' : Time) :
    reducedEnergy 𝓕 ρ χ ψ a b t = reducedEnergy 𝓕 ρ χ ψ a b t' := by
  refine Time.eq_of_deriv_eq_zero
    (deriv_integral_box (contDiff_reducedEnergyDensity hχ hψ) a b).1 (fun t => ?_) t t'
  have h1 := h.deriv_reducedEnergy hχ hψ hab hχp hψp t
  simp only [zero_mul, integral_zero, neg_zero] at h1
  exact h1

/-- With resistivity the energy in a periodic box does not increase. -/
lemma IsReducedMHD.reducedEnergy_le (h : IsReducedMHD 𝓕 ρ η B₀ χ ψ) (hη : 0 ≤ η)
    (hχ : ContDiff ℝ 4 ↿χ) (hψ : ContDiff ℝ 4 ↿ψ) (hab : a ≤ b)
    (hχp : ∀ t, IsBoxPeriodic a b (χ t)) (hψp : ∀ t, IsBoxPeriodic a b (ψ t)) {t t' : Time}
    (ht : t.val ≤ t'.val) :
    reducedEnergy 𝓕 ρ χ ψ a b t' ≤ reducedEnergy 𝓕 ρ χ ψ a b t := by
  have hd (r : ℝ) := Time.hasDerivAt_comp_toRealCLE_symm _ r
    ((deriv_integral_box (contDiff_reducedEnergyDensity (𝓕 := 𝓕) (ρ := ρ) hχ hψ) a b).1 ⟨r⟩)
  have h1 : Antitone fun r : ℝ => reducedEnergy 𝓕 ρ χ ψ a b ⟨r⟩ := by
    refine antitone_of_deriv_nonpos (fun r => (hd r).differentiableAt) fun r => ?_
    refine (hd r).deriv.trans_le ?_
    refine (h.deriv_reducedEnergy hχ hψ hab hχp hψp ⟨r⟩).trans_le ?_
    exact neg_nonpos.mpr (integral_nonneg fun y => by positivity)
  exact h1 ht

end Plasma
