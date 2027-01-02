/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Alpha.Plasma.FluidModel.ConvectiveDerivative
public import Alpha.Plasma.FluidModel.MomentumEquation
public import Alpha.Plasma.FluidModel.OhmsLaw
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
/-!

# The momentum equation of a plasma as a single fluid

The sum of the momentum equations of the electrons and the ions.

## i. Overview

The plasma has ions of charge `e` and electrons of charge `-e` with equal densities `n`. The sum of
the momentum equations of both species is an equation for the velocity `V` of the centre of mass.
The electric force cancels, and the magnetic force is `J ⨯ B`.

The momentum flux relative to the motion with velocity `V` contains the pressure tensors of both
species about their own mean velocities and a part that is quadratic in the current density,
`m_i m_e J J / ((m_i + m_e) n e²)`. This part is the flux due to the relative motion of the species.
It is retained here.

## ii. Key results

- `Plasma.SingleFluid.relativeStress` : The momentum flux of the relative motion.
- `Plasma.SingleFluid.IsIonElectronPlasma.momentum_balance` : The sum in conservative form.
- `Plasma.SingleFluid.IsIonElectronPlasma.momentum_equation` : The sum as an equation of motion.

## iii. Table of contents

- A. The plasma of ions and electrons
- B. The momentum flux
- C. The conservative form
- D. The equation of motion

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, on the reduction of the two-fluid equations. [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace Plasma

open KineticTheory

open ClassicalMechanics ClassicalMechanics.ChargedParticle

namespace SingleFluid

open Time Space InnerProductSpace Electromagnetism Matrix MeasureTheory
    KineticTheory.VelocityDistribution

/-!

## A. The plasma of ions and electrons

-/

/-- The distribution functions `fi` of singly charged ions and `fe` of electrons satisfy the kinetic
equations with the collision terms `Ci` and `Ce`. The densities are equal and do not vanish.
Collisions do not create particles and conserve the total momentum. -/
structure IsIonElectronPlasma (ion electron : ChargedParticle) (e : ℝ) (E : ElectricField)
    (B : MagneticField) (Ci Ce fi fe : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  /-- The elementary charge `e` is not zero. -/
  charge_ne_zero : e ≠ 0
  /-- The ions have the charge `e`. -/
  charge_ion : ion.charge = e
  /-- The electrons have the charge `-e`. -/
  charge_electron : electron.charge = -e
  /-- The ions satisfy the kinetic equation with the Lorentz force and the collision term `Ci`. -/
  kinetic_ion : ion.IsKineticSolution E B Ci fi
  /-- The electrons satisfy the kinetic equation with the Lorentz force and the collision term `Ce`.
  -/
  kinetic_electron : electron.IsKineticSolution E B Ce fe
  /-- The densities of electrons and ions are equal. -/
  density_eq : ∀ t x, density (fe t x) = density (fi t x)
  /-- The density does not vanish. -/
  density_ne_zero : ∀ t x, density (fi t x) ≠ 0
  /-- Collisions do not create or destroy ions. -/
  particles_ion : ∀ t x, ∫ v, Ci t x v = 0
  /-- Collisions do not create or destroy electrons. -/
  particles_electron : ∀ t x, ∫ v, Ce t x v = 0
  /-- Collisions conserve the total momentum of ions and electrons. -/
  momentum : ∀ t x i,
    (∫ v, ion.mass * v i * Ci t x v) + ∫ v, electron.mass * v i * Ce t x v = 0

/-- The momentum flux `m_i m_e J J / ((m_i + m_e) n e²)` of the relative motion of ions and
electrons with the current density `J`. -/
noncomputable def relativeStress (mi me e n : ℝ) (J : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => mi * me / ((mi + me) * n * e ^ 2) * J i * J j

variable {ion electron : ChargedParticle} {e : ℝ} {E : ElectricField} {B : MagneticField}
  {R : Time → ℝ}
  {Ci Ce fi fe : Time → Space → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The velocity of the centre of mass of the ions and electrons at a point. -/
noncomputable def plasmaVelocity (ion electron : ChargedParticle) (fi fe : VelocityDistribution) :
    EuclideanSpace ℝ (Fin 3) :=
  massVelocity ion.mass electron.mass (meanVelocity fi) (meanVelocity fe)

/-- The current density of the ions and electrons at a point. -/
noncomputable def plasmaCurrent (e : ℝ) (fi fe : VelocityDistribution) : EuclideanSpace ℝ (Fin 3) :=
  currentDensity e (density fi) (meanVelocity fi) (meanVelocity fe)

/-- The stress tensor in the frame of the centre of mass. It is the sum of the pressure tensors of
both species and the momentum flux of their relative motion. -/
noncomputable def plasmaStress (ion electron : ChargedParticle) (e : ℝ)
    (fi fe : VelocityDistribution) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pressureTensor fi ion.mass + pressureTensor fe electron.mass +
    relativeStress ion.mass electron.mass e (density fi) (plasmaCurrent e fi fe)

/-!

## B. The momentum flux

-/

/-- The sum of the masses of two species is not zero. -/
private lemma mass_add_ne_zero (ion electron : ChargedParticle) : ion.mass + electron.mass ≠ 0 :=
  (add_pos ion.mass_pos electron.mass_pos).ne'

namespace IsIonElectronPlasma

variable (h : IsIonElectronPlasma ion electron e E B Ci Ce fi fe)

include h

/-- The sum of the momentum densities is `(m_i + m_e) n V`. -/
lemma momentumDensity_eq (t : Time) (x : Space) (i : Fin 3) :
    ion.mass * particleFlux (fi t x) i + electron.mass * particleFlux (fe t x) i =
      (ion.mass + electron.mass) * (density (fi t x) *
        plasmaVelocity ion electron (fi t x) (fe t x) i) := by
  have hm := mass_add_ne_zero ion electron
  have hn := h.density_ne_zero t x
  rw [particleFlux_eq hn, particleFlux_eq (h.density_eq t x ▸ hn), h.density_eq]
  simp only [plasmaVelocity, massVelocity, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- The sum of the momentum fluxes of both species is the flux `(m_i + m_e) n V V` of the motion of
the centre of mass and the stress tensor in its frame. -/
lemma momentumFlux_eq (hfi : HasBoundedVelocities fi R) (hfe : HasBoundedVelocities fe R)
    (t : Time) (x : Space) (i j : Fin 3) :
    momentumFlux (fi t x) ion.mass i j + momentumFlux (fe t x) electron.mass i j =
      (ion.mass + electron.mass) * (density (fi t x) *
        plasmaVelocity ion electron (fi t x) (fe t x) i *
          plasmaVelocity ion electron (fi t x) (fe t x) j) +
        plasmaStress ion electron e (fi t x) (fe t x) i j := by
  have hn := h.density_ne_zero t x
  have hi0 : Integrable (fi t x) := by
    simpa using hfi.integrable_mul (g := fun _ => 1) continuous_const t x
  have he0 : Integrable (fe t x) := by
    simpa using hfe.integrable_mul (g := fun _ => 1) continuous_const t x
  have hs := momentumFlux_add_eq (ui := meanVelocity (fi t x)) (ue := meanVelocity (fe t x))
    (mass_add_ne_zero ion electron) h.charge_ne_zero hn i j
  rw [VelocityDistribution.momentumFlux_eq ion.mass hi0 (hfi.integrable_mul (by fun_prop) t x) hn,
    VelocityDistribution.momentumFlux_eq electron.mass he0 (hfe.integrable_mul (by fun_prop) t x)
      (h.density_eq t x ▸ hn), h.density_eq]
  simp only [plasmaStress, relativeStress, plasmaCurrent, plasmaVelocity, Matrix.add_apply,
    Matrix.of_apply]
  linear_combination hs

/-- The sum of the Lorentz forces on both species per unit volume is `J ⨯ B`. -/
lemma lorentzForce_eq (t : Time) (x : Space) (i : Fin 3) :
    ion.charge * (density (fi t x) * E t x i + (particleFlux (fi t x) ⨯ₑ₃ B t x) i) +
        electron.charge * (density (fe t x) * E t x i + (particleFlux (fe t x) ⨯ₑ₃ B t x) i) =
      (plasmaCurrent e (fi t x) (fe t x) ⨯ₑ₃ B t x) i := by
  have hn := h.density_ne_zero t x
  rw [particleFlux_eq hn, particleFlux_eq (h.density_eq t x ▸ hn), h.density_eq, h.charge_ion,
    h.charge_electron]
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two, plasmaCurrent, currentDensity, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] <;>
  ring

/-!

## C. The conservative form

-/

/-- The sum of the momentum balances of ions and electrons. The momentum of the centre of mass
changes by the flux `(m_i + m_e) n V V`, the stress tensor and the force `J ⨯ B`. -/
lemma momentum_balance (hfi : HasBoundedVelocities fi R) (hfe : HasBoundedVelocities fe R)
    (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun t => (ion.mass + electron.mass) * (density (fi t x) *
        plasmaVelocity ion electron (fi t x) (fe t x) i)) t +
      ∑ j, ∂[j] (fun x => (ion.mass + electron.mass) * (density (fi t x) *
        plasmaVelocity ion electron (fi t x) (fe t x) i *
          plasmaVelocity ion electron (fi t x) (fe t x) j) +
            plasmaStress ion electron e (fi t x) (fe t x) i j) x =
      (plasmaCurrent e (fi t x) (fe t x) ⨯ₑ₃ B t x) i := by
  have hi := h.kinetic_ion.momentum_balance (hfi.hasDecayingVelocities 6) le_rfl t x i
  have he := h.kinetic_electron.momentum_balance (hfe.hasDecayingVelocities 6) le_rfl t x i
  have hit : DifferentiableAt ℝ (fun t => ion.mass * particleFlux (fi t x) i) t :=
    (hfi.differentiable_moment_time (g := fun v => v i) (by fun_prop) x t).const_mul _
  have het : DifferentiableAt ℝ (fun t => electron.mass * particleFlux (fe t x) i) t :=
    (hfe.differentiable_moment_time (g := fun v => v i) (by fun_prop) x t).const_mul _
  have hix (j : Fin 3) : DifferentiableAt ℝ (fun x => momentumFlux (fi t x) ion.mass i j) x :=
    (hfi.differentiable_moment_space (g := fun v => v i * v j) (by fun_prop) t).const_mul _ x
  have hex (j : Fin 3) : DifferentiableAt ℝ (fun x => momentumFlux (fe t x) electron.mass i j) x :=
    (hfe.differentiable_moment_space (g := fun v => v i * v j) (by fun_prop) t).const_mul _ x
  have h1 : ∂ₜ (fun t => ion.mass * particleFlux (fi t x) i +
      electron.mass * particleFlux (fe t x) i) t =
        ∂ₜ (fun t => ion.mass * particleFlux (fi t x) i) t +
          ∂ₜ (fun t => electron.mass * particleFlux (fe t x) i) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_add hit het]
    rfl
  have h2 (j : Fin 3) : ∂[j]
      (fun x => momentumFlux (fi t x) ion.mass i j + momentumFlux (fe t x) electron.mass i j) x =
        ∂[j] (fun x => momentumFlux (fi t x) ion.mass i j) x +
        ∂[j] (fun x => momentumFlux (fe t x) electron.mass i j) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_add (hix j) (hex j)]
    rfl
  simp only [← h.momentumDensity_eq, ← h.momentumFlux_eq hfi hfe]
  rw [h1]
  simp only [h2, Finset.sum_add_distrib]
  linear_combination hi + he + h.lorentzForce_eq t x i + h.momentum t x i

/-!

## D. The equation of motion

-/

/-- The equation of continuity for the velocity of the centre of mass. -/
lemma continuity (hfi : HasBoundedVelocities fi R) (hfe : HasBoundedVelocities fe R)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => density (fi t x)) t +
      (∇ ⬝ fun x => density (fi t x) • plasmaVelocity ion electron (fi t x) (fe t x)) x = 0 := by
  have hm := mass_add_ne_zero ion electron
  have hi := h.kinetic_ion.continuity (hfi.hasDecayingVelocities 5) le_rfl t x
  have he := h.kinetic_electron.continuity (hfe.hasDecayingVelocities 5) le_rfl t x
  rw [h.particles_ion] at hi
  simp only [h.particles_electron, h.density_eq] at he
  have hix (j : Fin 3) : DifferentiableAt ℝ (fun x => particleFlux (fi t x) j) x :=
    hfi.differentiable_moment_space (g := fun v => v j) (by fun_prop) t x
  have hex (j : Fin 3) : DifferentiableAt ℝ (fun x => particleFlux (fe t x) j) x :=
    hfe.differentiable_moment_space (g := fun v => v j) (by fun_prop) t x
  have hfun (j : Fin 3) : (fun x => (density (fi t x) •
      plasmaVelocity ion electron (fi t x) (fe t x)) j) =
        fun x => ion.mass / (ion.mass + electron.mass) * particleFlux (fi t x) j +
          electron.mass / (ion.mass + electron.mass) * particleFlux (fe t x) j := by
    funext x
    have hx := h.momentumDensity_eq t x j
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -hx
  have hd (j : Fin 3) : ∂[j] (fun x => (density (fi t x) •
      plasmaVelocity ion electron (fi t x) (fe t x)) j) x =
        ion.mass / (ion.mass + electron.mass) * ∂[j] (fun x => particleFlux (fi t x) j) x +
          electron.mass / (ion.mass + electron.mass) *
            ∂[j] (fun x => particleFlux (fe t x) j) x := by
    rw [hfun]
    simp only [Space.deriv_eq]
    rw [fderiv_fun_add ((hix j).const_mul _) ((hex j).const_mul _), fderiv_const_mul (hix j),
      fderiv_const_mul (hex j)]
    rfl
  simp only [Space.div, Fin.sum_univ_three] at hi he ⊢
  simp only [hd]
  have hone : ion.mass / (ion.mass + electron.mass) +
      electron.mass / (ion.mass + electron.mass) = 1 := by
    rw [← add_div, div_self hm]
  linear_combination ion.mass / (ion.mass + electron.mass) * hi +
    electron.mass / (ion.mass + electron.mass) * he -
      ∂ₜ (fun t => density (fi t x)) t * hone

/-- The velocity of the centre of mass is a differentiable function of the position and of the
time. -/
private lemma differentiable_plasmaVelocity (hfi : HasBoundedVelocities fi R)
    (hfe : HasBoundedVelocities fe R) (t : Time) (x : Space) (i : Fin 3) :
    (Differentiable ℝ fun x => plasmaVelocity ion electron (fi t x) (fe t x) i) ∧
      Differentiable ℝ fun t => plasmaVelocity ion electron (fi t x) (fe t x) i := by
  have hn := h.density_ne_zero
  have hne (t : Time) (x : Space) : density (fe t x) ≠ 0 := h.density_eq t x ▸ hn t x
  simp only [plasmaVelocity, massVelocity, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨(((hfi.differentiable_flux_and_meanVelocity_space hn t i).2.const_mul _).fun_add
      ((hfe.differentiable_flux_and_meanVelocity_space hne t i).2.const_mul _)).const_mul _,
    (((hfi.differentiable_density_and_meanVelocity_time hn x i).2.const_mul _).fun_add
      ((hfe.differentiable_density_and_meanVelocity_time hne x i).2.const_mul _)).const_mul _⟩

omit h in
/-- The density is a differentiable function of the position. -/
private lemma differentiable_density (hfi : HasBoundedVelocities fi R) (t : Time) :
    Differentiable ℝ fun x => density (fi t x) := by
  simpa [density] using hfi.differentiable_moment_space (g := fun _ => 1) contDiff_const t

/-- The stress tensor is a differentiable function of the position. -/
private lemma differentiableAt_plasmaStress (hfi : HasBoundedVelocities fi R)
    (hfe : HasBoundedVelocities fe R) (t : Time) (x : Space) (i j : Fin 3) :
    DifferentiableAt ℝ (fun x => plasmaStress ion electron e (fi t x) (fe t x) i j) x := by
  have hVx (i : Fin 3) := (h.differentiable_plasmaVelocity hfi hfe t x i).1
  have hfun : (fun x => plasmaStress ion electron e (fi t x) (fe t x) i j) =
      fun x => momentumFlux (fi t x) ion.mass i j + momentumFlux (fe t x) electron.mass i j -
        (ion.mass + electron.mass) * (density (fi t x) *
          plasmaVelocity ion electron (fi t x) (fe t x) i *
            plasmaVelocity ion electron (fi t x) (fe t x) j) := by
    funext x
    rw [h.momentumFlux_eq hfi hfe]
    ring
  rw [hfun]
  exact (((hfi.differentiable_moment_space (g := fun v => v i * v j) (by fun_prop) t).const_mul _
    x).fun_add ((hfe.differentiable_moment_space (g := fun v => v i * v j) (by fun_prop)
      t).const_mul _ x)).fun_sub
        ((((differentiable_density hfi t).fun_mul (hVx i)).fun_mul (hVx j)).const_mul _ x)

/-- The equation of motion of the plasma as a single fluid. The acceleration of an element that
moves with the centre of mass is due to the force `J ⨯ B` and the divergence of the stress tensor,
which includes the momentum flux of the relative motion of the species. -/
lemma momentum_equation (hfi : HasBoundedVelocities fi R) (hfe : HasBoundedVelocities fe R)
    (t : Time) (x : Space) (i : Fin 3) :
    (ion.mass + electron.mass) * density (fi t x) *
        convectiveDeriv (fun t x => plasmaVelocity ion electron (fi t x) (fe t x))
          (fun t x => plasmaVelocity ion electron (fi t x) (fe t x) i) t x =
      (plasmaCurrent e (fi t x) (fe t x) ⨯ₑ₃ B t x) i -
        ∑ j, ∂[j] (fun x => plasmaStress ion electron e (fi t x) (fe t x) i j) x := by
  have hVx (i : Fin 3) := (h.differentiable_plasmaVelocity hfi hfe t x i).1
  have hVt := (h.differentiable_plasmaVelocity hfi hfe t x i).2
  have hnx := differentiable_density hfi t
  have hnt := (hfi.differentiable_density_and_meanVelocity_time h.density_ne_zero x i).1
  have hF (j : Fin 3) : DifferentiableAt ℝ (fun x => (ion.mass + electron.mass) *
      (density (fi t x) * plasmaVelocity ion electron (fi t x) (fe t x) i *
        plasmaVelocity ion electron (fi t x) (fe t x) j)) x :=
    ((hnx.fun_mul (hVx i)).fun_mul (hVx j)).const_mul _ x
  have hb := h.momentum_balance hfi hfe t x i
  have hc := deriv_time_mul_add_sum_deriv (n := fun t x => density (fi t x))
    (w := fun t x => plasmaVelocity ion electron (fi t x) (fe t x) i)
    (u := fun t x => plasmaVelocity ion electron (fi t x) (fe t x)) (hnt t) (hnx x) (hVt t)
    (hVx i x) ((differentiable_euclidean.mpr hVx) x) (h.continuity hfi hfe t x)
  have h1 : ∂ₜ (fun t => (ion.mass + electron.mass) * (density (fi t x) *
      plasmaVelocity ion electron (fi t x) (fe t x) i)) t = (ion.mass + electron.mass) *
        ∂ₜ (fun t => density (fi t x) * plasmaVelocity ion electron (fi t x) (fe t x) i) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_const_mul ((hnt t).fun_mul (hVt t))]
    rfl
  have h2 (j : Fin 3) : ∂[j] (fun x => (ion.mass + electron.mass) * (density (fi t x) *
      plasmaVelocity ion electron (fi t x) (fe t x) i *
        plasmaVelocity ion electron (fi t x) (fe t x) j) +
          plasmaStress ion electron e (fi t x) (fe t x) i j) x =
      (ion.mass + electron.mass) * ∂[j] (fun x => density (fi t x) *
        plasmaVelocity ion electron (fi t x) (fe t x) i *
          plasmaVelocity ion electron (fi t x) (fe t x) j) x +
        ∂[j] (fun x => plasmaStress ion electron e (fi t x) (fe t x) i j) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_add (hF j) (h.differentiableAt_plasmaStress hfi hfe t x i j),
      fderiv_const_mul (((hnx.fun_mul (hVx i)).fun_mul (hVx j)) x)]
    rfl
  rw [h1] at hb
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum] at hb
  linear_combination hb - (ion.mass + electron.mass) * hc

end IsIonElectronPlasma

end SingleFluid

end Plasma
