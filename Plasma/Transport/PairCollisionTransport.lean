/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.SpaceAndTime.Space.CrossProductIdentities
/-!

# Transport across a magnetic field by electron-ion collisions

The friction between electrons and ions moves both species at the same rate.

## i. Overview

In a steady state without inertia the forces on the electrons and on the ions balance,
`q n (E + u ⨯ B) - ∇p + R = 0`. The friction force `R_e = -α (u_e - u_i)` on the electrons is
opposite to that on the ions, `R_i = -R_e`, where `α = m_e n_e ν_ei` for a collision frequency
`ν_ei`. The plasma is quasineutral, `q_e n_e + q_i n_i = 0`.

Let `N` be a direction perpendicular to the magnetic field. The component of the particle flux along
`N` is the sum of the fluxes by the electric drift and the diamagnetic drift and the collisional
flux `-α ∂_N (p_e + p_i) / (q_e² n_e B²)` for the electrons. The collisional fluxes of the two
species carry opposite electric currents. They are therefore ambipolar for any radial electric
field, as a consequence of the conservation of momentum in collisions.

The result differs from that of a model with a constant drag on each species. In that model both
species diffuse independently, with coefficients that depend on their own collision frequency and
temperature. Here the flux is driven by the gradient of the total pressure, it is proportional to
the friction, and collisions between like particles do not contribute.

## ii. Key results

- `Plasma.IsPairForceBalance` : The force balance of the two species.
- `Plasma.IsPairForceBalance.relative_flow` : The relative velocity of the species.
- `Plasma.IsPairForceBalance.electron_flux` : The flux of the electrons.
- `Plasma.IsPairForceBalance.ion_flux` : The flux of the ions.
- `Plasma.IsPairForceBalance.charge_flux` : The radial current is that of the diamagnetic drifts.

## iii. Table of contents

- A. The force balance
- B. The fluxes

## iv. References

* P. Helander and D. J. Sigmar, Collisional Transport in Magnetized Plasmas.
  [ref: helander_sigmar_2002]
* S. I. Braginskii, Transport processes in a plasma. [ref: braginskii_1965]
-/

@[expose] public section

namespace Plasma

open InnerProductSpace Matrix Space

/-!

## A. The force balance

-/

/-- The balance of the electric and magnetic forces, the pressure gradient and the friction for
electrons and ions. The magnetic field has the strength `B` and the direction `b`, and `α` is the
coefficient of friction. -/
structure IsPairForceBalance (qe qi ne ni B α : ℝ) (b E Ge Gi ue ui : EuclideanSpace ℝ (Fin 3)) :
    Prop where
  /-- The electric charge density vanishes. -/
  quasineutral : qe * ne + qi * ni = 0
  /-- The balance of forces on the electrons. -/
  electron : (qe * ne) • (E + B • (ue ⨯ₑ₃ b)) - Ge - α • (ue - ui) = 0
  /-- The balance of forces on the ions. -/
  ion : (qi * ni) • (E + B • (ui ⨯ₑ₃ b)) - Gi + α • (ue - ui) = 0

namespace IsPairForceBalance

variable {qe qi ne ni B α : ℝ} {b E Ge Gi ue ui N : EuclideanSpace ℝ (Fin 3)}

/-!

## B. The fluxes

-/

/-- The triple product with a vector `N` that is perpendicular to a unit vector `b`. -/
private lemma inner_cross_cross_perp (hb : ‖b‖ = 1) (hN : ⟪b, N⟫_ℝ = 0)
    (u : EuclideanSpace ℝ (Fin 3)) : ⟪u ⨯ₑ₃ b, b ⨯ₑ₃ N⟫_ℝ = -⟪u, N⟫_ℝ := by
  rw [Space.inner_cross_cross, hN, real_inner_self_eq_norm_sq, hb]
  ring

/-- The triple product is invariant under a cyclic permutation. -/
private lemma inner_cross_perp (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u ⨯ₑ₃ b, N⟫_ℝ = ⟪u, b ⨯ₑ₃ N⟫_ℝ := by
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The component of the relative velocity that is perpendicular to the magnetic field and to the
direction `N` follows from the gradient of the total pressure along `N`. It does not depend on the
friction. -/
lemma relative_flow (h : IsPairForceBalance qe qi ne ni B α b E Ge Gi ue ui)
    (hq : qe * ne ≠ 0) (hB : B ≠ 0) (N : EuclideanSpace ℝ (Fin 3)) :
    ⟪ue - ui, b ⨯ₑ₃ N⟫_ℝ = ⟪Ge + Gi, N⟫_ℝ / (qe * ne * B) := by
  have h1 := congrArg (fun x => ⟪x, N⟫_ℝ) h.electron
  have h2 := congrArg (fun x => ⟪x, N⟫_ℝ) h.ion
  have h3 : qi * ni = -(qe * ne) := by linarith [h.quasineutral]
  simp only [h3, inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left,
    inner_cross_perp] at h1 h2
  rw [inner_sub_left, inner_add_left, eq_div_iff (mul_ne_zero hq hB)]
  linarith

/-- The flux of the electrons in a direction `N` perpendicular to the magnetic field. The terms are
the electric drift, the diamagnetic flux and the flux by collisions, which is driven by the gradient
of the total pressure. -/
lemma electron_flux (h : IsPairForceBalance qe qi ne ni B α b E Ge Gi ue ui)
    (hq : qe * ne ≠ 0) (hB : B ≠ 0) (hb : ‖b‖ = 1) (hN : ⟪b, N⟫_ℝ = 0) :
    ne * ⟪ue, N⟫_ℝ = ne * ⟪E ⨯ₑ₃ b, N⟫_ℝ / B - ⟪Ge ⨯ₑ₃ b, N⟫_ℝ / (qe * B) -
      α / (qe ^ 2 * ne * B ^ 2) * ⟪Ge + Gi, N⟫_ℝ := by
  have h1 := congrArg (fun x => ⟪x, b ⨯ₑ₃ N⟫_ℝ) h.electron
  have h2 := h.relative_flow hq hB N
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left,
    inner_cross_cross_perp hb hN] at h1 h2
  rw [h2] at h1
  rw [inner_cross_perp, inner_cross_perp, inner_add_left]
  have hqe := left_ne_zero_of_mul hq
  have hne := right_ne_zero_of_mul hq
  field_simp at h1 ⊢
  linarith

/-- The flux of the ions in a direction `N` perpendicular to the magnetic field. -/
lemma ion_flux (h : IsPairForceBalance qe qi ne ni B α b E Ge Gi ue ui)
    (hq : qe * ne ≠ 0) (hB : B ≠ 0) (hb : ‖b‖ = 1) (hN : ⟪b, N⟫_ℝ = 0) :
    ni * ⟪ui, N⟫_ℝ = ni * ⟪E ⨯ₑ₃ b, N⟫_ℝ / B - ⟪Gi ⨯ₑ₃ b, N⟫_ℝ / (qi * B) -
      α / (qi ^ 2 * ni * B ^ 2) * ⟪Ge + Gi, N⟫_ℝ := by
  have h3 : qi * ni = -(qe * ne) := by linarith [h.quasineutral]
  have hswap : IsPairForceBalance qi qe ni ne B α b E Gi Ge ui ue := by
    refine ⟨by linarith [h.quasineutral], ?_, ?_⟩
    · rw [← h.ion]
      module
    · rw [← h.electron]
      module
  have h4 := hswap.electron_flux (by rw [h3]; exact neg_ne_zero.mpr hq) hB hb hN
  rwa [add_comm Gi Ge] at h4

/-- The electric current of the two fluxes is the diamagnetic current. The fluxes by the electric
drift and by collisions carry no current, so that the transport by collisions is ambipolar. -/
lemma charge_flux (h : IsPairForceBalance qe qi ne ni B α b E Ge Gi ue ui)
    (hB : B ≠ 0) (hb : ‖b‖ = 1) (hN : ⟪b, N⟫_ℝ = 0) :
    qe * (ne * ⟪ue, N⟫_ℝ) + qi * (ni * ⟪ui, N⟫_ℝ) = -(⟪(Ge + Gi) ⨯ₑ₃ b, N⟫_ℝ / B) := by
  have h1 := congrArg (fun x => ⟪x, b ⨯ₑ₃ N⟫_ℝ) h.electron
  have h2 := congrArg (fun x => ⟪x, b ⨯ₑ₃ N⟫_ℝ) h.ion
  have h3 : qi * ni = -(qe * ne) := by linarith [h.quasineutral]
  simp only [h3, inner_sub_left, inner_add_left, real_inner_smul_left, inner_zero_left,
    inner_cross_cross_perp hb hN] at h1 h2
  rw [inner_cross_perp, inner_add_left, ← mul_assoc, ← mul_assoc, h3, ← neg_div, eq_div_iff hB]
  linarith

end IsPairForceBalance

end Plasma
