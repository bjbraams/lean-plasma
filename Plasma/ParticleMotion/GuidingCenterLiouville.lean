/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Plasma.ParticleMotion.GuidingCenter
import Plasma.VectorCalculus.CrossProduct
/-!

# Conservation of phase space volume by guiding centers

Liouville's theorem for the guiding center equations.

## i. Overview

The motion of a guiding center with fixed magnetic moment `μ` is a motion in the space of positions
and parallel velocities. The volume element that is conserved is not `dX du` but `B*∥ dX du` with
the factor `B*∥ = b ⬝ B*`. The flux of volume has the components
`B*∥ dX/dt = u B* + E* ⨯ b` and `B*∥ du/dt = (q / m) E* ⬝ B*`, which are smooth functions of the
position also where `B*∥` vanishes.

Liouville's theorem is the identity
`∂B*∥/∂t + ∇ ⬝ (B*∥ dX/dt) + ∂(B*∥ du/dt)/∂u = 0`. It holds for all potentials and for every
vector field `b`. It expresses that `B*` and `E*` are the fields of the modified potentials
`A + (m u / q) b` and `φ + (μ / q) B`. They satisfy `∇ ⬝ B* = 0` and `∂B*/∂t = -∇ ⨯ E*`.

## ii. Key results

- `Plasma.Species.modifiedVectorPotential`, `Plasma.Species.modifiedScalarPotential` : The modified
  potentials.
- `Plasma.Species.div_modifiedMagneticField`, `Plasma.Species.curl_modifiedElectricField` : The
  modified fields satisfy the homogeneous Maxwell equations.
- `Plasma.Species.guidingCenter_liouville` : Liouville's theorem.

## iii. Table of contents

- A. The modified potentials
- B. The flux of volume
- C. Liouville's theorem

## iv. References

* R. G. Littlejohn, Variational principles of guiding centre motion. [ref: littlejohn_1983]
* J. R. Cary and A. J. Brizard, Hamiltonian theory of guiding-center motion.
  [ref: cary_brizard_2009]
-/

@[expose] public section

namespace Plasma

open Time Space InnerProductSpace Electromagnetism Matrix

namespace Species

variable (s : Species) (φ : Time → Space → ℝ) (A b : Time → Space → EuclideanSpace ℝ (Fin 3))
  (B : Time → Space → ℝ)

/-!

## A. The modified potentials

-/

/-- The modified vector potential `A + (m u / q) b`. -/
noncomputable def modifiedVectorPotential (u : ℝ) (t : Time) (x : Space) :
    EuclideanSpace ℝ (Fin 3) := A t x + (s.mass * u / s.charge) • b t x

/-- The modified scalar potential `φ + (μ / q) B`. -/
noncomputable def modifiedScalarPotential (μ : ℝ) (t : Time) (x : Space) : ℝ :=
  φ t x + μ / s.charge * B t x

variable {s φ A b B}

/-- A twice continuously differentiable function of time and position is twice continuously
differentiable in position at a fixed time. -/
private lemma slice {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → Space → M}
    (hf : ContDiff ℝ 2 ↿f) (t : Time) : ContDiff ℝ 2 (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- A twice continuously differentiable function of time and position is differentiable in time at a
fixed position. -/
private lemma differentiable_at_point {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : Time → Space → M} (hf : ContDiff ℝ 2 ↿f) (x : Space) :
    Differentiable ℝ fun t => f t x :=
  (hf.differentiable two_ne_zero).comp (differentiable_id.prodMk (differentiable_const x))

/-- The gradient of a twice continuously differentiable function is differentiable. -/
private lemma differentiable_grad {f : Space → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (∇ f) := by
  refine differentiable_euclidean.mpr fun i => ?_
  have h1 : ContDiff ℝ 1 fun x => fderiv ℝ f x (basis i) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact h1.differentiable one_ne_zero

/-- The modified vector potential is twice continuously differentiable if the vector potential and
the direction of the field are. -/
private lemma contDiff_modifiedVectorPotential (hA : ContDiff ℝ 2 ↿A) (hb : ContDiff ℝ 2 ↿b)
    (u : ℝ) : ContDiff ℝ 2 ↿(s.modifiedVectorPotential A b u) :=
  hA.add (hb.const_smul _)

/-- The modified magnetic field is the curl of the modified vector potential. -/
lemma modifiedMagneticField_eq_curl (hA : ContDiff ℝ 2 ↿A) (hb : ContDiff ℝ 2 ↿b) (t : Time)
    (x : Space) (u : ℝ) :
    s.modifiedMagneticField A b t x u = (∇ ⨯ s.modifiedVectorPotential A b u t) x := by
  have hAt := (slice hA t).differentiable two_ne_zero
  have hbt := (slice hb t).differentiable two_ne_zero
  have h : s.modifiedVectorPotential A b u t = A t + (s.mass * u / s.charge) • b t := rfl
  rw [h, curl_add _ _ hAt (hbt.const_smul _), curl_smul _ _ hbt]
  rfl

/-- The modified electric field is the field of the modified potentials. -/
lemma modifiedElectricField_eq (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) (t : Time) (x : Space) (u μ : ℝ) :
    s.modifiedElectricField φ A b B t x u μ = -∇ (s.modifiedScalarPotential φ B μ t) x -
      ∂ₜ (fun t => s.modifiedVectorPotential A b u t x) t := by
  have hφt := (slice hφ t).differentiable two_ne_zero
  have hBt := (slice hB t).differentiable two_ne_zero
  have h1 : s.modifiedScalarPotential φ B μ t = φ t + (μ / s.charge) • B t := rfl
  have h2 : ∂ₜ (fun t => s.modifiedVectorPotential A b u t x) t =
      ∂ₜ (fun t => A t x) t + (s.mass * u / s.charge) • ∂ₜ (fun t => b t x) t := by
    simp only [modifiedVectorPotential, Time.deriv_eq]
    rw [fderiv_fun_add (differentiable_at_point hA x t)
      ((differentiable_at_point hb x t).fun_const_smul _),
      fderiv_fun_const_smul (differentiable_at_point hb x t)]
    rfl
  rw [h1, grad_add _ _ hφt (hBt.const_smul _), grad_smul _ _ hBt, h2, modifiedElectricField,
    electricFieldOfPotentials]
  simp only [Pi.add_apply, Pi.smul_apply]
  module

/-- The modified magnetic field has no divergence. -/
lemma div_modifiedMagneticField (hA : ContDiff ℝ 2 ↿A) (hb : ContDiff ℝ 2 ↿b) (t : Time)
    (x : Space) (u : ℝ) : (∇ ⬝ fun x => s.modifiedMagneticField A b t x u) x = 0 := by
  simp only [modifiedMagneticField_eq_curl hA hb]
  exact congrFun (div_of_curl_eq_zero _ (slice (contDiff_modifiedVectorPotential hA hb u) t)) x

/-- The modified fields satisfy Faraday's law `∂B*/∂t = -∇ ⨯ E*` at a fixed parallel velocity and
magnetic moment. -/
lemma curl_modifiedElectricField (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) (t : Time) (x : Space) (u μ : ℝ) :
    ∂ₜ (fun t => s.modifiedMagneticField A b t x u) t =
      -(∇ ⨯ fun x => s.modifiedElectricField φ A b B t x u μ) x := by
  have hP := contDiff_modifiedVectorPotential (s := s) hA hb u
  have hΦ : ContDiff ℝ 2 ↿(s.modifiedScalarPotential φ B μ) := hφ.add (contDiff_const.mul hB)
  simp only [modifiedMagneticField_eq_curl hA hb, modifiedElectricField_eq hφ hA hb hB]
  rw [time_deriv_curl_commute _ _ _ hP]
  have hg := differentiable_grad (slice hΦ t)
  have h1 : (fun x => -∇ (s.modifiedScalarPotential φ B μ t) x -
      ∂ₜ (fun t => s.modifiedVectorPotential A b u t x) t) =
        -∇ (s.modifiedScalarPotential φ B μ t) -
          fun x => ∂ₜ (fun t => s.modifiedVectorPotential A b u t x) t := rfl
  rw [h1, curl_sub _ _ hg.neg (time_deriv_differentiable_space hP t), curl_neg _ hg,
    curl_of_grad_eq_zero _ (slice hΦ t), neg_zero, zero_sub, Pi.neg_apply, neg_neg]

/-!

## B. The flux of volume

-/

variable (s φ A b B) in
/-- The density of volume `B*∥ = b ⬝ B*` in the space of positions and parallel velocities. -/
noncomputable def guidingCenterVolumeDensity (t : Time) (x : Space) (u : ℝ) : ℝ :=
  ⟪b t x, s.modifiedMagneticField A b t x u⟫_ℝ

variable (s φ A b B) in
/-- The flux of volume `u B* + E* ⨯ b` in space. -/
noncomputable def guidingCenterSpaceFlux (μ : ℝ) (t : Time) (x : Space) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  u • s.modifiedMagneticField A b t x u + s.modifiedElectricField φ A b B t x u μ ⨯ₑ₃ b t x

variable (s φ A b B) in
/-- The flux of volume `(q / m) E* ⬝ B*` in the direction of the parallel velocity. -/
noncomputable def guidingCenterVelocityFlux (μ : ℝ) (t : Time) (x : Space) (u : ℝ) : ℝ :=
  s.charge / s.mass *
    ⟪s.modifiedElectricField φ A b B t x u μ, s.modifiedMagneticField A b t x u⟫_ℝ

/-- The fluxes are the density of volume times the rates of change of the position and the parallel
velocity of a guiding center. -/
lemma IsGuidingCenterMotion.volumeDensity_smul_velocity {X : Time → Space} {u μ θ : Time → ℝ}
    (h : s.IsGuidingCenterMotion φ A b B X u μ θ) (hq : s.charge ≠ 0)
    (hφ : Differentiable ℝ ↿φ) (hA : Differentiable ℝ ↿A) (hb : Differentiable ℝ ↿b)
    (hB : Differentiable ℝ ↿B) {t : Time} (hunit : ‖b t (X t)‖ = 1)
    (hpar : s.guidingCenterVolumeDensity A b t (X t) (u t) ≠ 0) :
    s.guidingCenterVolumeDensity A b t (X t) (u t) • ∂ₜᵥ X t =
        s.guidingCenterSpaceFlux φ A b B (μ t) t (X t) (u t) ∧
      s.guidingCenterVolumeDensity A b t (X t) (u t) * ∂ₜ u t =
        s.guidingCenterVelocityFlux φ A b B (μ t) t (X t) (u t) := by
  obtain ⟨h1, h2⟩ := h.velocity_eq hq hφ hA hb hB hunit hpar
  have hm := s.mass_ne_zero
  rw [← guidingCenterVolumeDensity] at h1 h2
  refine ⟨by rw [h1, smul_inv_smul₀ hpar, guidingCenterSpaceFlux], ?_⟩
  rw [guidingCenterVelocityFlux]
  field_simp at h2 ⊢
  linarith

/-!

## C. Liouville's theorem

-/

/-- The modified magnetic field is a differentiable function of the position. -/
private lemma differentiable_modifiedMagneticField (hA : ContDiff ℝ 2 ↿A) (hb : ContDiff ℝ 2 ↿b)
    (t : Time) (u : ℝ) : Differentiable ℝ fun x => s.modifiedMagneticField A b t x u := by
  have hP := contDiff_modifiedVectorPotential (s := s) hA hb u
  refine differentiable_euclidean.mpr fun i => ?_
  have hc (j k : Fin 3) : Differentiable ℝ
      (∂[j] fun x => s.modifiedVectorPotential A b u t x k) := by
    have h1 : ContDiff ℝ 1 fun x =>
        fderiv ℝ (fun x => s.modifiedVectorPotential A b u t x k) x (basis j) :=
      ((contDiff_euclidean.mp (slice hP t) k).fderiv_right (by norm_num)).clm_apply
        contDiff_const
    exact h1.differentiable one_ne_zero
  simp only [modifiedMagneticField_eq_curl hA hb]
  fin_cases i
  · exact (hc 1 2).sub (hc 2 1)
  · exact (hc 2 0).sub (hc 0 2)
  · exact (hc 0 1).sub (hc 1 0)

/-- The derivative of the flux in the direction of the parallel velocity. The modified fields are
linear functions of the parallel velocity. -/
private lemma deriv_guidingCenterVelocityFlux (hq : s.charge ≠ 0) (t : Time) (x : Space)
    (u μ : ℝ) : _root_.deriv (fun u => s.guidingCenterVelocityFlux φ A b B μ t x u) u =
      ⟪s.modifiedElectricField φ A b B t x u μ, (∇ ⨯ b t) x⟫_ℝ -
        ⟪∂ₜ (fun t => b t x) t, s.modifiedMagneticField A b t x u⟫_ℝ := by
  have hm := s.mass_ne_zero
  have hl : HasDerivAt (fun u : ℝ => s.mass * u / s.charge) (s.mass / s.charge) u := by
    simpa using ((hasDerivAt_id u).const_mul s.mass).div_const s.charge
  have hE : HasDerivAt (fun u => s.modifiedElectricField φ A b B t x u μ)
      (-((s.mass / s.charge) • ∂ₜ (fun t => b t x) t)) u :=
    (hl.smul_const _).const_sub _
  have hB' : HasDerivAt (fun u => s.modifiedMagneticField A b t x u)
      ((s.mass / s.charge) • (∇ ⨯ b t) x) u := (hl.smul_const _).const_add _
  refine ((hE.inner ℝ hB').const_mul (s.charge / s.mass)).deriv.trans ?_
  rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

/-- Liouville's theorem for guiding centers. The motion conserves the volume `B*∥ dX du` in the
space of positions and parallel velocities. -/
theorem guidingCenter_liouville (hq : s.charge ≠ 0) (hφ : ContDiff ℝ 2 ↿φ) (hA : ContDiff ℝ 2 ↿A)
    (hb : ContDiff ℝ 2 ↿b) (hB : ContDiff ℝ 2 ↿B) (t : Time) (x : Space) (u μ : ℝ) :
    ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u) t +
        (∇ ⬝ fun x => s.guidingCenterSpaceFlux φ A b B μ t x u) x +
      _root_.deriv (fun u => s.guidingCenterVelocityFlux φ A b B μ t x u) u = 0 := by
  have hP := contDiff_modifiedVectorPotential (s := s) hA hb u
  have hΦ : ContDiff ℝ 2 ↿(s.modifiedScalarPotential φ B μ) := hφ.add (contDiff_const.mul hB)
  have hbx := (slice hb t).differentiable two_ne_zero
  have hBt : Differentiable ℝ fun t => s.modifiedMagneticField A b t x u := by
    simp only [modifiedMagneticField_eq_curl hA hb]
    exact curl_differentiable_time _ hP x
  have hBx := differentiable_modifiedMagneticField (s := s) hA hb t u
  have hEx : Differentiable ℝ fun x => s.modifiedElectricField φ A b B t x u μ := by
    simp only [modifiedElectricField_eq hφ hA hb hB]
    exact (differentiable_grad (slice hΦ t)).neg.sub (time_deriv_differentiable_space hP t)
  -- The rate of change of the density of volume.
  have h1 : ∂ₜ (fun t => s.guidingCenterVolumeDensity A b t x u) t =
      -⟪b t x, (∇ ⨯ fun x => s.modifiedElectricField φ A b B t x u μ) x⟫_ℝ +
        ⟪∂ₜ (fun t => b t x) t, s.modifiedMagneticField A b t x u⟫_ℝ := by
    have h := fderiv_inner_apply ℝ (differentiable_at_point hb x t) (hBt t) 1
    rw [← inner_neg_right, ← curl_modifiedElectricField hφ hA hb hB]
    exact h
  -- The divergence of the flux in space.
  have h2 : (∇ ⬝ fun x => s.guidingCenterSpaceFlux φ A b B μ t x u) x =
      ⟪b t x, (∇ ⨯ fun x => s.modifiedElectricField φ A b B t x u μ) x⟫_ℝ -
        ⟪s.modifiedElectricField φ A b B t x u μ, (∇ ⨯ b t) x⟫_ℝ := by
    have h3 : (fun x => s.guidingCenterSpaceFlux φ A b B μ t x u) =
        (u • fun x => s.modifiedMagneticField A b t x u) +
          fun x => s.modifiedElectricField φ A b B t x u μ ⨯ₑ₃ b t x := rfl
    rw [h3, div_add _ _ (hBx.const_smul u) (differentiable_fun_cross hEx hbx), Pi.add_apply,
      div_smul _ _ hBx, Pi.smul_apply, div_modifiedMagneticField hA hb, smul_zero, zero_add]
    exact div_cross _ _ hEx hbx x
  rw [h1, h2, deriv_guidingCenterVelocityFlux hq]
  ring

end Species

end Plasma
