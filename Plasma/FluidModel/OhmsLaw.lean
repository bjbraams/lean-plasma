/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.CrossProduct
public import Plasma.SpaceAndTime.Space.CrossProductIdentities
/-!

# The generalized Ohm's law

The electric field in a plasma of electrons and ions from the electron momentum equation.

## i. Overview

In a plasma of electrons and singly charged ions with equal densities `n`, the two mean velocities
are determined by the velocity `u` of the centre of mass and the current density `J = e n (uᵢ -
uₑ)`. The momentum equation of the electrons, solved for the electric field, is the generalized
Ohm's law. It contains the Hall term `J ⨯ B`, the electron pressure, friction and the inertia of the
electrons.

The relations are algebraic. They hold at one point of space and time, with the divergence of the
electron pressure tensor, the friction force and the electron acceleration as given vectors.

## ii. Key results

- `Plasma.SingleFluid.ionVelocity_eq`, `Plasma.SingleFluid.electronVelocity_eq` : The velocities of
  the species in terms of `u` and `J`.
- `Plasma.SingleFluid.momentumFlux_add_eq` : The momentum flux of the mean motion in terms of `u`
  and `J`.
- `Plasma.SingleFluid.ohm_ion` : Ohm's law with the ion velocity.
- `Plasma.SingleFluid.ohm_massVelocity` : Ohm's law with the velocity of the centre of mass.
- `Plasma.SingleFluid.inner_hall` : The Hall term does no work.

## iii. Table of contents

- A. The velocities of the species
- B. The generalized Ohm's law
- C. The work of the Hall term

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on the reduction of the two-fluid equations. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace Plasma

namespace SingleFluid

open Space InnerProductSpace Matrix

variable {mi me e n : ℝ} {ui ue u J E B P R a : EuclideanSpace ℝ (Fin 3)}

/-!

## A. The velocities of the species

-/

/-- The velocity of the centre of mass of ions with velocity `ui` and electrons with velocity
`ue`, at equal densities. -/
noncomputable def massVelocity (mi me : ℝ) (ui ue : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (mi + me)⁻¹ • (mi • ui + me • ue)

/-- The current density `e n (ui - ue)` of singly charged ions and electrons of equal density. -/
noncomputable def currentDensity (e n : ℝ) (ui ue : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (e * n) • (ui - ue)

/-- The ion velocity in terms of the velocity of the centre of mass and the current density. -/
lemma ionVelocity_eq (hm : mi + me ≠ 0) (he : e ≠ 0) (hn : n ≠ 0) :
    ui = massVelocity mi me ui ue + (me / (mi + me) / (e * n)) • currentDensity e n ui ue := by
  ext i
  simp only [massVelocity, currentDensity, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  field_simp
  ring

/-- The electron velocity in terms of the velocity of the centre of mass and the current
density. -/
lemma electronVelocity_eq (hm : mi + me ≠ 0) (he : e ≠ 0) (hn : n ≠ 0) :
    ue = massVelocity mi me ui ue - (mi / (mi + me) / (e * n)) • currentDensity e n ui ue := by
  ext i
  simp only [massVelocity, currentDensity, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  field_simp
  ring

/-- Ions and electrons of equal velocity carry no current. -/
lemma currentDensity_eq_zero_iff (he : e ≠ 0) (hn : n ≠ 0) :
    currentDensity e n ui ue = 0 ↔ ui = ue := by
  rw [currentDensity, smul_eq_zero, or_iff_right (mul_ne_zero he hn), sub_eq_zero]

/-- The sum of the momentum fluxes of the mean motion of both species is that of the motion of the
centre of mass and a part that is quadratic in the current density. -/
lemma momentumFlux_add_eq (hm : mi + me ≠ 0) (he : e ≠ 0) (hn : n ≠ 0) (i j : Fin 3) :
    mi * n * ui i * ui j + me * n * ue i * ue j =
      (mi + me) * n * massVelocity mi me ui ue i * massVelocity mi me ui ue j +
        mi * me / ((mi + me) * n * e ^ 2) * currentDensity e n ui ue i *
          currentDensity e n ui ue j := by
  simp only [massVelocity, currentDensity, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  field_simp
  ring

/-!

## B. The generalized Ohm's law

-/

/-- The generalized Ohm's law with the ion velocity. The electrons have acceleration `a`. They are
subject to the electric and magnetic force, the divergence `P` of their pressure tensor and the
friction force `R`. -/
lemma ohm_ion (he : e ≠ 0) (hn : n ≠ 0)
    (h : (me * n) • a = -((e * n) • (E + ue ⨯ₑ₃ B)) - P + R) :
    E + ui ⨯ₑ₃ B = (e * n)⁻¹ • (currentDensity e n ui ue ⨯ₑ₃ B - P + R) - (me / e) • a := by
  have hcross : currentDensity e n ui ue ⨯ₑ₃ B = (e * n) • (ui ⨯ₑ₃ B) - (e * n) • (ue ⨯ₑ₃ B) := by
    rw [currentDensity, cross_smul_left, cross_sub_left, smul_sub]
  have ha : (me / e) • a = (e * n)⁻¹ • ((me * n) • a) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [ha, h, hcross, ← smul_sub]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp
  ring

/-- The generalized Ohm's law with the velocity of the centre of mass. The Hall term is reduced by
the fraction of the mass carried by the ions. -/
lemma ohm_massVelocity (hm : mi + me ≠ 0) (he : e ≠ 0) (hn : n ≠ 0)
    (h : (me * n) • a = -((e * n) • (E + ue ⨯ₑ₃ B)) - P + R) :
    E + massVelocity mi me ui ue ⨯ₑ₃ B =
      (e * n)⁻¹ • ((mi / (mi + me)) • (currentDensity e n ui ue ⨯ₑ₃ B) - P + R) -
        (me / e) • a := by
  have hi : ui ⨯ₑ₃ B = massVelocity mi me ui ue ⨯ₑ₃ B +
      (me / (mi + me) / (e * n)) • (currentDensity e n ui ue ⨯ₑ₃ B) := by
    rw [← cross_smul_left, ← cross_add_left, ← ionVelocity_eq hm he hn]
  have ho := ohm_ion (ui := ui) he hn h
  rw [hi] at ho
  ext i
  have hoi := congrArg (fun w => w i) ho
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hoi ⊢
  have hf : (mi / (mi + me)) = 1 - me / (mi + me) := by
    field_simp
    ring
  rw [hf]
  have hd : me / (mi + me) / (e * n) = (e * n)⁻¹ * (me / (mi + me)) := by rw [div_eq_inv_mul]
  rw [hd] at hoi
  linear_combination hoi

/-!

## C. The work of the Hall term

-/

/-- In the field given by `E + u ⨯ B = (e n)⁻¹ (J ⨯ B)` the Hall term does no work. The power
`J ⬝ E` is that of the magnetic force on the moving fluid. -/
lemma inner_hall (h : E + u ⨯ₑ₃ B = (e * n)⁻¹ • (J ⨯ₑ₃ B)) :
    ⟪J, E⟫_ℝ = ⟪J ⨯ₑ₃ B, u⟫_ℝ := by
  have hE : E = (e * n)⁻¹ • (J ⨯ₑ₃ B) - u ⨯ₑ₃ B := by rw [← h, add_sub_cancel_right]
  rw [hE, inner_sub_right, real_inner_smul_right, real_inner_comm, inner_cross_left_self]
  simp only [inner_eq_three, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

end SingleFluid

end Plasma
