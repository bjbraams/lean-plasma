/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.FluidModel.ConvectiveDerivative
public import Plasma.VectorCalculus.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The double-adiabatic equations

A collisionless fluid with different pressures along and across the field.

## i. Overview

In a collisionless magnetized plasma the pressure `p⊥` across the magnetic field differs from the
pressure `p∥` along the field. In the double-adiabatic model of Chew, Goldberger and Low the
quantities `p⊥ / (n B)` and `p∥ B² / n³` are constant along the motion of the fluid. The first
expresses the constancy of the magnetic moment, the second that of the longitudinal invariant.

The magnetic field is carried by the fluid. Its strength changes at the rate `B (σ - ∇ ⬝ u)`, where
`σ = b ⬝ (b ⬝ ∇) u` is the rate of stretching along the direction `b` of the field. The two
invariants are then equivalent to the equations `dp⊥/dt = -p⊥ (2 ∇ ⬝ u - σ)` and
`dp∥/dt = -p∥ (∇ ⬝ u + 2 σ)`. The internal energy `p⊥ + p∥ / 2` changes by compression and by the
work of the anisotropic pressure.

## ii. Key results

- `Plasma.fieldStretching` : The rate of stretching along the field.
- `Plasma.IsCarriedField` : A magnetic field that is carried by the fluid.
- `Plasma.IsCarriedField.convectiveDeriv_norm` : The rate of change of the field strength.
- `Plasma.perpendicularInvariant_iff`, `Plasma.parallelInvariant_iff` : The two pressure equations.
- `Plasma.doubleAdiabatic_internalEnergy` : The equation for the internal energy.

## iii. Table of contents

- A. The strength of the magnetic field
- B. The pressure equations
- C. The internal energy

## iv. References

* G. F. Chew, M. L. Goldberger and F. E. Low, The Boltzmann equation and the one-fluid
  hydromagnetic equations in the absence of particle collisions.
  [ref: chew_goldberger_low_1956]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Matrix

variable {u B : Time → Space → EuclideanSpace ℝ (Fin 3)} {n pPerp pPar : Time → Space → ℝ}
  {t : Time} {x : Space}

/-!

## A. The strength of the magnetic field

-/

/-- The rate of stretching `σ = ∑ b_i b_j ∂_j u_i` of a fluid along the direction `b = B / |B|` of
the magnetic field. -/
noncomputable def fieldStretching (u B : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time)
    (x : Space) : ℝ :=
  (∑ i, B t x i * ∑ j, B t x j * ∂[j] (fun x => u t x i) x) / ‖B t x‖ ^ 2

/-- The magnetic field `B` is carried by the fluid with velocity `u`,
`dB/dt = (B ⬝ ∇) u - B (∇ ⬝ u)`. -/
structure IsCarriedField (u B : Time → Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The equation for the rate of change of the field. -/
  equation : ∀ t x i, convectiveDeriv u (fun t x => B t x i) t x =
    ∑ j, B t x j * ∂[j] (fun x => u t x i) x - B t x i * (∇ ⬝ u t) x
  /-- The velocity is differentiable in time and space. -/
  differentiable_velocity : Differentiable ℝ ↿u
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿B

/-- The field strength is differentiable in time and in position at a point where the magnetic field
is not zero. -/
private lemma differentiableAt_fieldStrength (hB : Differentiable ℝ ↿B) (h0 : B t x ≠ 0) :
    DifferentiableAt ℝ (fun t => ‖B t x‖) t ∧ DifferentiableAt ℝ (fun x => ‖B t x‖) x := by
  have hBt : DifferentiableAt ℝ (fun t => B t x) t :=
    (hB.comp (differentiable_id.prodMk (differentiable_const x))) t
  have hBx : DifferentiableAt ℝ (B t) x :=
    (hB.comp ((differentiable_const t).prodMk differentiable_id)) x
  exact ⟨hBt.norm ℝ h0, hBx.norm ℝ h0⟩

/-- The strength of a field that is carried by the fluid changes at the rate `B (σ - ∇ ⬝ u)`. -/
lemma IsCarriedField.convectiveDeriv_norm (h : IsCarriedField u B)
    (h0 : B t x ≠ 0) : convectiveDeriv u (fun t x => ‖B t x‖) t x =
      ‖B t x‖ * (fieldStretching u B t x - (∇ ⬝ u t) x) := by
  have hB := h.differentiable_magneticField
  have hBi (i : Fin 3) : Differentiable ℝ ↿(fun t x => B t x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hB
  have hBit (i : Fin 3) : DifferentiableAt ℝ (fun t => B t x i) t :=
    ((hBi i).comp (differentiable_id.prodMk (differentiable_const x))) t
  have hBix (i : Fin 3) : DifferentiableAt ℝ (fun x => B t x i) x :=
    ((hBi i).comp ((differentiable_const t).prodMk differentiable_id)) x
  obtain ⟨hnt, hnx⟩ := differentiableAt_fieldStrength hB h0
  have hn0 : ‖B t x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h1 : convectiveDeriv u (fun t x => ‖B t x‖ * ‖B t x‖) t x =
      2 * ∑ i, B t x i * convectiveDeriv u (fun t x => B t x i) t x := by
    have h2 : (fun t x => ‖B t x‖ * ‖B t x‖) = fun t x =>
        B t x 0 * B t x 0 + B t x 1 * B t x 1 + B t x 2 * B t x 2 := by
      funext t x
      rw [← real_inner_self_eq_norm_mul_norm, inner_eq_three]
    have h3 (i : Fin 3) := convectiveDeriv_mul (u := u) (g := fun t x => B t x i)
      (h := fun t x => B t x i) (hBit i) (hBix i) (hBit i) (hBix i)
    have h4 : convectiveDeriv u (fun t x =>
        B t x 0 * B t x 0 + B t x 1 * B t x 1 + B t x 2 * B t x 2) t x =
        convectiveDeriv u (fun t x => B t x 0 * B t x 0) t x +
          convectiveDeriv u (fun t x => B t x 1 * B t x 1) t x +
            convectiveDeriv u (fun t x => B t x 2 * B t x 2) t x := by
      have hst (i : Fin 3) := (hBit i).fun_mul (hBit i)
      have hsx (i : Fin 3) := (hBix i).fun_mul (hBix i)
      simp only [convectiveDeriv, Time.deriv_eq, Space.deriv_eq, Fin.sum_univ_three]
      rw [fderiv_fun_add ((hst 0).fun_add (hst 1)) (hst 2), fderiv_fun_add (hst 0) (hst 1),
        fderiv_fun_add ((hsx 0).fun_add (hsx 1)) (hsx 2), fderiv_fun_add (hsx 0) (hsx 1)]
      simp only [_root_.add_apply]
      ring
    rw [h2, h4, h3, h3, h3, Fin.sum_univ_three]
    ring
  rw [convectiveDeriv_mul hnt hnx hnt hnx] at h1
  have h5 : ∑ i, B t x i * convectiveDeriv u (fun t x => B t x i) t x =
      ‖B t x‖ ^ 2 * (fieldStretching u B t x - (∇ ⬝ u t) x) := by
    have h6 : ‖B t x‖ ^ 2 = B t x 0 * B t x 0 + B t x 1 * B t x 1 + B t x 2 * B t x 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_three]
    rw [mul_sub, fieldStretching, mul_div_cancel₀ _ (pow_ne_zero 2 hn0), h6]
    simp only [h.equation t x, Fin.sum_univ_three]
    ring
  rw [h5] at h1
  refine mul_left_cancel₀ hn0 ?_
  linarith

/-!

## B. The pressure equations

-/

/-- If the products `f g` and `h k` are equal at all times and positions, then their convective
derivatives according to the product rule are equal. -/
private lemma convectiveDeriv_congr_mul {f g h k : Time → Space → ℝ}
    (hfg : ∀ t x, f t x * g t x = h t x * k t x) (hf : Differentiable ℝ ↿f)
    (hgt : DifferentiableAt ℝ (fun t => g t x) t) (hgx : DifferentiableAt ℝ (g t) x)
    (hht : DifferentiableAt ℝ (fun t => h t x) t) (hhx : DifferentiableAt ℝ (h t) x)
    (hkt : DifferentiableAt ℝ (fun t => k t x) t) (hkx : DifferentiableAt ℝ (k t) x) :
    f t x * convectiveDeriv u g t x + g t x * convectiveDeriv u f t x =
      h t x * convectiveDeriv u k t x + k t x * convectiveDeriv u h t x := by
  have hft : DifferentiableAt ℝ (fun t => f t x) t :=
    (hf.comp (differentiable_id.prodMk (differentiable_const x))) t
  have hfx : DifferentiableAt ℝ (f t) x :=
    (hf.comp ((differentiable_const t).prodMk differentiable_id)) x
  rw [← convectiveDeriv_mul hft hfx hgt hgx, ← convectiveDeriv_mul hht hhx hkt hkx]
  simp only [hfg]

variable (hn : Differentiable ℝ ↿n) (hu : Differentiable ℝ ↿u) (hB : Differentiable ℝ ↿B)
  (hn0 : ∀ t x, n t x ≠ 0) (hB0 : ∀ t x, B t x ≠ 0)
  (hc : ∀ t x, ∂ₜ (fun t => n t x) t + (∇ ⬝ fun x => n t x • u t x) x = 0)
  (hcar : IsCarriedField u B)

include hn hu hB hn0 hB0 hc hcar

/-- The quantity `p⊥ / (n B)` is constant along the motion of the fluid if and only if
`dp⊥/dt = -p⊥ (2 ∇ ⬝ u - σ)`. -/
lemma perpendicularInvariant_iff (hp : Differentiable ℝ ↿pPerp) :
    convectiveDeriv u (fun t x => pPerp t x / (n t x * ‖B t x‖)) t x = 0 ↔
      convectiveDeriv u pPerp t x +
        pPerp t x * (2 * (∇ ⬝ u t) x - fieldStretching u B t x) = 0 := by
  have hnt : DifferentiableAt ℝ (fun t => n t x) t :=
    (hn.comp (differentiable_id.prodMk (differentiable_const x))) t
  have hnx : DifferentiableAt ℝ (n t) x :=
    (hn.comp ((differentiable_const t).prodMk differentiable_id)) x
  have hux : DifferentiableAt ℝ (u t) x :=
    (hu.comp ((differentiable_const t).prodMk differentiable_id)) x
  have hpt : DifferentiableAt ℝ (fun t => pPerp t x) t :=
    (hp.comp (differentiable_id.prodMk (differentiable_const x))) t
  have hpx : DifferentiableAt ℝ (pPerp t) x :=
    (hp.comp ((differentiable_const t).prodMk differentiable_id)) x
  obtain ⟨hbt, hbx⟩ := differentiableAt_fieldStrength hB (hB0 t x)
  have hb0 (t : Time) (x : Space) : ‖B t x‖ ≠ 0 := norm_ne_zero_iff.mpr (hB0 t x)
  have hnb := convectiveDeriv_mul (u := u) (h := fun t x => ‖B t x‖) hnt hnx hbt hbx
  rw [hcar.convectiveDeriv_norm (hB0 t x), convectiveDeriv_density hnx hux (hc t x)] at hnb
  have h1 (t : Time) (x : Space) : n t x * ‖B t x‖ ≠ 0 := mul_ne_zero (hn0 t x) (hb0 t x)
  have hnbt := hnt.fun_mul hbt
  have hnbx := hnx.fun_mul hbx
  have hqt : DifferentiableAt ℝ (fun t => pPerp t x / (n t x * ‖B t x‖)) t := by
    simp only [div_eq_mul_inv]
    exact DifferentiableAt.fun_mul hpt (hnbt.fun_inv (h1 t x))
  have hqx : DifferentiableAt ℝ (fun x => pPerp t x / (n t x * ‖B t x‖)) x := by
    simp only [div_eq_mul_inv]
    exact DifferentiableAt.fun_mul hpx (hnbx.fun_inv (h1 t x))
  have h2 := convectiveDeriv_mul (u := u) (g := fun t x => pPerp t x / (n t x * ‖B t x‖))
    (h := fun t x => n t x * ‖B t x‖) hqt hqx hnbt hnbx
  simp only [div_mul_cancel₀ _ (h1 _ _)] at h2
  rw [hnb] at h2
  have h3 : convectiveDeriv u pPerp t x + pPerp t x * (2 * (∇ ⬝ u t) x - fieldStretching u B t x) =
      n t x * ‖B t x‖ *
        convectiveDeriv u (fun t x => pPerp t x / (n t x * ‖B t x‖)) t x := by
    have h4 : pPerp t x / (n t x * ‖B t x‖) * (n t x * ‖B t x‖) = pPerp t x :=
      div_mul_cancel₀ _ (h1 t x)
    refine (congrArg (· + _) h2).trans ?_
    linear_combination (2 * (∇ ⬝ u t) x - fieldStretching u B t x) * (-h4)
  rw [h3, mul_eq_zero, or_iff_right (h1 t x)]

/-- The quantity `p∥ B² / n³` is constant along the motion of the fluid if and only if
`dp∥/dt = -p∥ (∇ ⬝ u + 2 σ)`. -/
lemma parallelInvariant_iff (hp : Differentiable ℝ ↿pPar) :
    convectiveDeriv u (fun t x => pPar t x * ‖B t x‖ ^ 2 / n t x ^ 3) t x = 0 ↔
      convectiveDeriv u pPar t x +
        pPar t x * ((∇ ⬝ u t) x + 2 * fieldStretching u B t x) = 0 := by
  have hnt : DifferentiableAt ℝ (fun t => n t x) t :=
    (hn.comp (differentiable_id.prodMk (differentiable_const x))) t
  have hnx : DifferentiableAt ℝ (n t) x :=
    (hn.comp ((differentiable_const t).prodMk differentiable_id)) x
  have hux : DifferentiableAt ℝ (u t) x :=
    (hu.comp ((differentiable_const t).prodMk differentiable_id)) x
  have hpt : DifferentiableAt ℝ (fun t => pPar t x) t :=
    (hp.comp (differentiable_id.prodMk (differentiable_const x))) t
  have hpx : DifferentiableAt ℝ (pPar t) x :=
    (hp.comp ((differentiable_const t).prodMk differentiable_id)) x
  obtain ⟨hbt, hbx⟩ := differentiableAt_fieldStrength hB (hB0 t x)
  have hb0 : ‖B t x‖ ≠ 0 := norm_ne_zero_iff.mpr (hB0 t x)
  have h1 (t : Time) (x : Space) : n t x ^ 3 ≠ 0 := pow_ne_zero 3 (hn0 t x)
  have hb2 := convectiveDeriv_comp (u := u) (g := fun t x => ‖B t x‖)
    (hasDerivAt_pow 2 ‖B t x‖) hbt hbx
  have hn3 := convectiveDeriv_comp (u := u) (hasDerivAt_pow 3 (n t x)) hnt hnx
  rw [hcar.convectiveDeriv_norm (hB0 t x)] at hb2
  rw [convectiveDeriv_density hnx hux (hc t x)] at hn3
  have hb2t := hbt.fun_pow 2
  have hb2x := hbx.fun_pow 2
  have hn3t := hnt.fun_pow 3
  have hn3x := hnx.fun_pow 3
  have hqt : DifferentiableAt ℝ (fun t => pPar t x * ‖B t x‖ ^ 2 / n t x ^ 3) t := by
    simp only [div_eq_mul_inv]
    exact DifferentiableAt.fun_mul (hpt.fun_mul hb2t) (hn3t.fun_inv (h1 t x))
  have hqx : DifferentiableAt ℝ (fun x => pPar t x * ‖B t x‖ ^ 2 / n t x ^ 3) x := by
    simp only [div_eq_mul_inv]
    exact DifferentiableAt.fun_mul (hpx.fun_mul hb2x) (hn3x.fun_inv (h1 t x))
  have h2 := convectiveDeriv_congr_mul (u := u) (t := t) (x := x) (f := pPar)
    (g := fun t x => ‖B t x‖ ^ 2) (h := fun t x => pPar t x * ‖B t x‖ ^ 2 / n t x ^ 3)
    (k := fun t x => n t x ^ 3) (fun t x => (div_mul_cancel₀ _ (h1 t x)).symm) hp hb2t hb2x
    hqt hqx hn3t hn3x
  rw [hb2, hn3] at h2
  have h3 : ‖B t x‖ ^ 2 * (convectiveDeriv u pPar t x +
      pPar t x * ((∇ ⬝ u t) x + 2 * fieldStretching u B t x)) = n t x ^ 3 *
        convectiveDeriv u (fun t x => pPar t x * ‖B t x‖ ^ 2 / n t x ^ 3) t x := by
    have h4 : pPar t x * ‖B t x‖ ^ 2 / n t x ^ 3 * n t x ^ 3 = pPar t x * ‖B t x‖ ^ 2 :=
      div_mul_cancel₀ _ (h1 t x)
    push_cast at h2
    linear_combination h2 - 3 * (∇ ⬝ u t) x * h4
  constructor
  · intro h5
    rw [h5, mul_zero] at h3
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hb0)
  · intro h5
    rw [h5, mul_zero] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (h1 t x)

omit hn hu hB hn0 hB0 hc hcar

/-!

## C. The internal energy

-/

/-- The internal energy `p⊥ + p∥ / 2` changes by compression and by the work of the anisotropic
pressure `p⊥ I + (p∥ - p⊥) b b`. -/
lemma doubleAdiabatic_internalEnergy (hperp : Differentiable ℝ ↿pPerp)
    (hpar : Differentiable ℝ ↿pPar)
    (h₁ : convectiveDeriv u pPerp t x +
      pPerp t x * (2 * (∇ ⬝ u t) x - fieldStretching u B t x) = 0)
    (h₂ : convectiveDeriv u pPar t x +
      pPar t x * ((∇ ⬝ u t) x + 2 * fieldStretching u B t x) = 0) :
    convectiveDeriv u (fun t x => pPerp t x + pPar t x / 2) t x +
      (pPerp t x + pPar t x / 2) * (∇ ⬝ u t) x + pPerp t x * (∇ ⬝ u t) x +
        (pPar t x - pPerp t x) * fieldStretching u B t x = 0 := by
  have h1t : DifferentiableAt ℝ (fun t => pPerp t x) t :=
    (hperp.comp (differentiable_id.prodMk (differentiable_const x))) t
  have h1x : DifferentiableAt ℝ (pPerp t) x :=
    (hperp.comp ((differentiable_const t).prodMk differentiable_id)) x
  have h2t : DifferentiableAt ℝ (fun t => pPar t x) t :=
    (hpar.comp (differentiable_id.prodMk (differentiable_const x))) t
  have h2x : DifferentiableAt ℝ (pPar t) x :=
    (hpar.comp ((differentiable_const t).prodMk differentiable_id)) x
  have h3 : convectiveDeriv u (fun t x => pPerp t x + pPar t x / 2) t x =
      convectiveDeriv u pPerp t x + convectiveDeriv u pPar t x / 2 := by
    simp only [convectiveDeriv, Time.deriv_eq, Space.deriv_eq, Fin.sum_univ_three, div_eq_mul_inv]
    rw [fderiv_fun_add h1t (h2t.mul_const _), fderiv_fun_add h1x (h2x.mul_const _),
      fderiv_mul_const h2t, fderiv_mul_const h2x]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [h3]
  linear_combination h₁ + h₂ / 2

end Plasma
